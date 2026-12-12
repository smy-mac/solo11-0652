"""RPB1 handoff containers: fit a verified RPB1 package into a fixed slot.

A handoff is a self-contained, losslessly recoverable representation of an
RPB1 package.  It carries proof semantics rather than the original bytes: a
derived clause is fully determined by its two antecedents and its pivot, so
the receiver recomputes every derived clause and re-emits the canonical RPB1
wire encoding, reproducing the original package byte for byte.  The original
length and CRC are carried explicitly, so recovery is only accepted when the
reproduced bytes are provably identical to the sender's package, without the
receiver ever needing the original file.

Container layout (fixed-width integers are unsigned little-endian)::

    offset 0   4 bytes  ASCII magic b'RPB2'
    offset 4   u8       container version, currently 1
    offset 5   u8       payload codec, 1 = zlib (RFC 1950)
    offset 6   u16      semantic payload format, currently 1
    offset 8   u32      length N of the compressed payload that follows
    offset 12  u32      length of the original RPB1 package
    offset 16  u32      zlib.crc32 of the original RPB1 package
    offset 20  u32      zlib.crc32 of the compressed payload
    offset 24  N bytes  compressed semantic payload
    after N   u32      zlib.crc32 over every preceding container byte

The semantic payload is documented in HANDOFF.md.  Every read issued here is
at most core.IO (64 KiB), and every declared bound is validated before it can
drive an over-limit read, allocation or expansion.
"""
from bisect import bisect_left
import struct
import zlib

from .core import (CRC, HEADER, IO, LIMIT, VARIABLE, Checker, Decoder, Error,
                   Step, encode, integer, write_all)

MAGIC = b'RPB2'
VERSION = 1
CODEC_ZLIB = 1
PAYLOAD_FORMAT = 1
WRAP = struct.Struct('<4sBBHIIII')
OVERHEAD = WRAP.size + CRC.size
SLOT_DEFAULT = 4352
SLOT_MAX = 32 << 20
# The lossless payload can never legitimately exceed the largest RPB1 budget.
PAYLOAD_LIMIT = LIMIT
MAG_WIDTH = 20
WIDTH_BITS = 8
# u16 record counts and final id bound the semantic header.
MAX_RECORDS = 65535


class BitWriter:
    """LSB-first bit packer; the final partial byte's padding stays zero."""

    def __init__(self):
        self.bytes = bytearray()
        self.acc = 0
        self.held = 0

    def put(self, value, width):
        self.acc |= (value & ((1 << width) - 1)) << self.held
        self.held += width
        while self.held >= 8:
            self.bytes.append(self.acc & 255)
            self.acc >>= 8
            self.held -= 8

    def finish(self):
        if self.held:
            self.bytes.append(self.acc)
            self.acc = 0
            self.held = 0
        return bytes(self.bytes)


class BitReader:
    """LSB-first bit reader with explicit truncation and padding checks."""

    def __init__(self, data):
        self.data = data
        self.pos = 0
        self.acc = 0
        self.held = 0

    def get(self, width):
        while self.held < width:
            if self.pos == len(self.data):
                raise Error('truncated')
            self.acc |= self.data[self.pos] << self.held
            self.pos += 1
            self.held += 8
        value = self.acc & ((1 << width) - 1)
        self.acc >>= width
        self.held -= width
        return value

    def finish(self):
        if self.pos != len(self.data):
            raise Error('handoff_trailing')
        if self.acc & ((1 << self.held) - 1):
            raise Error('handoff_padding')


PAYLOAD_HEAD = struct.Struct('<HHHHBBB')
PAYLOAD_HEAD_SIZE = PAYLOAD_HEAD.size


def _dictionary(proof):
    magnitudes = set()
    for clause in proof.axioms:
        for literal in clause:
            magnitudes.add(abs(literal))
    for step in proof.steps:
        magnitudes.add(step.pivot)
    dictionary = sorted(magnitudes)
    return dictionary, {magnitude: index for index, magnitude in enumerate(dictionary)}


def pack_semantic(proof):
    """Serialize proof semantics into the documented bit-packed payload."""
    a, s = len(proof.axioms), len(proof.steps)
    integer(a, 0, MAX_RECORDS, None)
    integer(s, 0, MAX_RECORDS, None)
    dictionary, index = _dictionary(proof)
    entries = len(dictionary)
    if entries > MAX_RECORDS:
        # The semantic header is u16; a package with more distinct magnitudes
        # cannot be represented, so fail explicitly rather than at struct pack.
        raise Error('handoff_capacity')
    index_width = max(1, (entries - 1).bit_length()) if entries else 1
    id_width = max(1, (a + s - 1).bit_length()) if a + s > 1 else 1
    head = PAYLOAD_HEAD.pack(a, s, proof.final, entries, index_width, id_width,
                             MAG_WIDTH)
    writer = BitWriter()
    previous = 0
    for magnitude in dictionary:
        # Strictly increasing magnitudes make this a non-negative 20-bit delta.
        writer.put(magnitude - previous - 1, MAG_WIDTH)
        previous = magnitude
    for clause in proof.axioms:
        writer.put(len(clause) - 1, WIDTH_BITS)
        for literal in clause:
            writer.put(1 if literal < 0 else 0, 1)
            writer.put(index[abs(literal)], index_width)
    for order, step in enumerate(proof.steps):
        current = a + order + 1
        writer.put(current - step.left, id_width)
        writer.put(current - step.right, id_width)
        writer.put(index[step.pivot], index_width)
    return head + writer.finish()


def _resolvent(left, right, pivot):
    """Canonical sorted-union resolvent, mirroring core.Checker's merge."""
    left_pos = bisect_left(left, pivot)
    right_pos = bisect_left(right, -pivot)
    if (left_pos == len(left) or left[left_pos] != pivot or
            right_pos == len(right) or right[right_pos] != -pivot):
        raise Error('pivot')
    out = []
    i = j = 0
    while i < len(left) or j < len(right):
        if i == left_pos:
            i += 1
            continue
        if j == right_pos:
            j += 1
            continue
        if i == len(left) and j == len(right):
            break
        if j == len(right) or (i < len(left) and left[i] < right[j]):
            out.append(left[i])
            i += 1
        elif i == len(left) or right[j] < left[i]:
            out.append(right[j])
            j += 1
        else:
            out.append(left[i])
            i += 1
            j += 1
    return tuple(out)


def unpack_semantic(data):
    """Rebuild a fully semantically checked Proof from the payload."""
    if len(data) < PAYLOAD_HEAD_SIZE:
        raise Error('truncated')
    a, s, final, entries, index_width, id_width, magnitude_width = \
        PAYLOAD_HEAD.unpack(data[:PAYLOAD_HEAD_SIZE])
    if magnitude_width != MAG_WIDTH or not 1 <= index_width <= 32 \
            or not 1 <= id_width <= 32:
        raise Error('handoff_header')
    integer(a, 0, MAX_RECORDS, None)
    integer(s, 0, MAX_RECORDS, None)
    integer(entries, 0, MAX_RECORDS, None)
    if entries == 0 and (a or s):
        raise Error('handoff_header')
    reader = BitReader(data[PAYLOAD_HEAD_SIZE:])
    dictionary = []
    magnitude = 0
    for _ in range(entries):
        magnitude += reader.get(magnitude_width) + 1
        if not 1 <= magnitude <= VARIABLE:
            raise Error('range')
        dictionary.append(magnitude)

    def dictionary_at(index):
        if not 0 <= index < entries:
            raise Error('range')
        return dictionary[index]

    checker = Checker(a, s, final)
    axioms = []
    steps = []

    def clause_at(identifier):
        return axioms[identifier - 1] if identifier <= a \
            else steps[identifier - a - 1].clause

    for _ in range(a):
        width = reader.get(WIDTH_BITS) + 1
        clause = []
        for _ in range(width):
            negative = reader.get(1)
            magnitude = dictionary_at(reader.get(index_width))
            clause.append(-magnitude if negative else magnitude)
        clause = tuple(clause)
        checker.reserve(width, 0, None)
        checker.add(clause, None, (None,) * 4)
        axioms.append(clause)
    for order in range(s):
        current = a + order + 1
        left = current - reader.get(id_width)
        right = current - reader.get(id_width)
        # Antecedents must be earlier records; validate before any indexing so
        # a forged reference cannot escape as a native IndexError.
        integer(left, 1, current - 1, None)
        integer(right, 1, current - 1, None)
        pivot = dictionary_at(reader.get(index_width))
        clause = _resolvent(clause_at(left), clause_at(right), pivot)
        step = Step(left, right, pivot, clause)
        checker.reserve(len(clause), 1, None)
        checker.add(clause, step, (None,) * 4)
        steps.append(step)
    reader.finish()
    return checker.proof()


def _decompress_bounded(compressed):
    """Decompress while capping output at PAYLOAD_LIMIT, without overrun.

    zlib.decompressobj streams fixed input chunks; the max_length argument
    bounds each expansion so a declared payload cannot drive unbounded memory.
    Output is rejected as soon as it would exceed the RPB1 budget, so the
    resident buffer never grows past PAYLOAD_LIMIT.
    """
    decompressor = zlib.decompressobj()
    out = bytearray()
    view = memoryview(compressed)
    pos = 0
    while pos < len(view):
        chunk = view[pos:pos + IO]
        pos += len(chunk)
        room = PAYLOAD_LIMIT - len(out)
        if room <= 0:
            raise Error('input_budget', PAYLOAD_LIMIT)
        try:
            piece = decompressor.decompress(chunk, room)
        except zlib.error as exc:
            raise Error('handoff_compression') from exc
        out.extend(piece)
        if len(out) > PAYLOAD_LIMIT:
            raise Error('input_budget', PAYLOAD_LIMIT)
    if decompressor.unused_data:
        raise Error('handoff_trailing')
    try:
        tail = decompressor.flush()
    except zlib.error as exc:
        raise Error('handoff_compression') from exc
    if len(out) + len(tail) > PAYLOAD_LIMIT:
        raise Error('input_budget', PAYLOAD_LIMIT)
    out.extend(tail)
    if not decompressor.eof:
        raise Error('truncated')
    return bytes(out)


class HandoffBuilder:
    """Streaming sender: verify the full RPB1 input before emitting anything."""

    def __init__(self):
        self._raw = bytearray()
        self._decoder = Decoder()
        self._crc = 0
        self._total = 0
        self._proof = None

    def feed(self, chunk):
        if self._proof is not None:
            raise Error('terminal')
        if self._total + len(chunk) > LIMIT:
            raise Error('input_budget', LIMIT)
        self._total += len(chunk)
        self._decoder.feed(chunk)
        self._crc = zlib.crc32(chunk, self._crc)
        self._raw.extend(chunk)

    def build(self):
        # finish() succeeds only at genuine EOF with the whole proof checked.
        proof = self._decoder.finish()
        self._proof = proof
        payload = pack_semantic(proof)
        compressor = zlib.compressobj(9)
        compressed = compressor.compress(payload) + compressor.flush()
        if len(compressed) > PAYLOAD_LIMIT:
            raise Error('output_budget')
        original_crc = zlib.crc32(self._raw)
        if original_crc != self._crc:
            raise Error('package_crc')
        header = WRAP.pack(MAGIC, VERSION, CODEC_ZLIB, PAYLOAD_FORMAT,
                           len(compressed), len(self._raw), original_crc,
                           zlib.crc32(compressed))
        body = header + compressed
        return body + CRC.pack(zlib.crc32(body)), proof

    @property
    def raw(self):
        return bytes(self._raw)


def write_container(container, sink, slot):
    """Publish a container, failing before any byte exceeds the slot."""
    integer(slot, OVERHEAD, SLOT_MAX, None)
    if len(container) > slot:
        raise Error('slot_budget', slot)
    write_all(sink, container)


class HandoffReader:
    """Streaming receiver bounded by the advertised slot end to end.

    The container is validated, decompressed and semantically reconstructed
    before any output exists.  Reconstruction re-encodes the proof and compares
    both length and CRC to the container's declarations, so a recovered package
    is accepted only when it is byte-identical to the sender's RPB1.
    """

    def __init__(self, slot):
        integer(slot, OVERHEAD, SLOT_MAX, None)
        self.slot = slot
        self._read = 0
        self._done = False
        self._proof = None
        self._recovered = None

    def _bounded(self, source, size, category):
        out = bytearray()
        while len(out) < size:
            take = min(IO, size - len(out), self.slot - self._read)
            if take <= 0:
                raise Error(category, self.slot)
            chunk = source.read(take)
            if not chunk:
                raise Error('truncated', self._read)
            self._read += len(chunk)
            out.extend(chunk)
        return bytes(out)

    def load(self, source):
        header_bytes = self._bounded(source, WRAP.size, 'slot_budget')
        magic, version, codec, payload_format, payload_len, original_len, \
            original_crc, payload_crc = WRAP.unpack(header_bytes)
        if magic != MAGIC:
            raise Error('magic')
        if (version != VERSION or codec != CODEC_ZLIB
                or payload_format != PAYLOAD_FORMAT):
            raise Error('handoff_header')
        # Validate all declarations against budgets before reading payload.
        if payload_len > PAYLOAD_LIMIT or original_len > LIMIT \
                or original_len < HEADER.size + CRC.size:
            raise Error('input_budget')
        if self._read + payload_len + CRC.size > self.slot:
            raise Error('slot_budget', self.slot)
        compressed = self._bounded(source, payload_len, 'slot_budget')
        if zlib.crc32(compressed) != payload_crc:
            raise Error('handoff_payload_crc')
        trailer = self._bounded(source, CRC.size, 'slot_budget')
        if zlib.crc32(header_bytes + compressed) != CRC.unpack(trailer)[0]:
            raise Error('handoff_container_crc')
        # EOF is a success condition: one bounded read must return no bytes.
        if source.read(1):
            raise Error('trailing', self._read)
        payload = _decompress_bounded(compressed)
        proof = unpack_semantic(payload)
        recovered = bytearray()

        class Sink:
            def write(self, data):
                recovered.extend(data)
                return len(data)

        encode(proof, Sink())
        if len(recovered) != original_len or zlib.crc32(recovered) != original_crc:
            raise Error('handoff_identity')
        self._proof = proof
        self._recovered = bytes(recovered)
        self._done = True
        return self._proof, self._recovered

    @property
    def recovered(self):
        if not self._done:
            raise Error('terminal')
        return self._recovered

    @property
    def proof(self):
        if not self._done:
            raise Error('terminal')
        return self._proof
