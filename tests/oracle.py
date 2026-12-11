"""Independent set semantics and wire reader used only for acceptance."""
import json
import struct
import zlib


def interpret(rows):
    _, a, s, final = rows[0]
    assert len(rows) == 1 + a + s
    clauses = {}
    for index, row in enumerate(rows[1:], 1):
        assert row[1] == index
        if index <= a:
            result = set(row[2])
        else:
            _, _, left, right, pivot, declared = row
            assert left != right and pivot in clauses[left] and -pivot in clauses[right]
            result = (clauses[left] - {pivot}) | (clauses[right] - {-pivot})
        assert sorted(result) == row[-1] and not result.intersection(-n for n in result)
        clauses[index] = result
    return 'verified_unsat' if final and not clauses[final] else 'incomplete'


def closure(rows, selected):
    edges = [(row[1], row[2:4]) for row in rows[1:] if row[0] == 'resolve']
    needed = {selected}
    for index, parents in reversed(edges):
        if index in needed:
            needed.update(parents)
    ids = {old: new for new, old in enumerate(sorted(needed), 1)}
    output = []
    for row in rows[1:]:
        if row[1] in needed:
            if row[0] == 'axiom':
                output.append([row[0], ids[row[1]], row[2]])
            else:
                output.append([row[0], ids[row[1]], ids[row[2]], ids[row[3]], *row[4:]])
    a = sum(row[0] == 'axiom' for row in output)
    return [['proof', a, len(output) - a, ids[selected]], *output]


def jsonl(rows):
    return ''.join(json.dumps(row, separators=(',', ':')) + '\n' for row in rows).encode('ascii')


def inspect_pack(data):
    magic, a, s, final, blocks = struct.unpack_from('<4sIIII', data)
    assert magic == b'RPB1'
    assert int.from_bytes(data[-4:], 'little') == zlib.crc32(data[:-4])
    rows = [['proof', a, s, final]]
    pos = 20
    for _ in range(blocks):
        start = pos
        kind, reserved, count, length = struct.unpack_from('<BBHI', data, pos)
        assert reserved == 0
        pos += 8
        end = pos + length

        def number():
            nonlocal pos
            digits = []
            while True:
                assert pos < end
                byte = data[pos]
                pos += 1
                digits.append(byte & 127)
                if byte < 128:
                    assert len(digits) <= 5 and (len(digits) == 1 or digits[-1])
                    return sum(digit * 128 ** i for i, digit in enumerate(digits))

        for _ in range(count):
            index = len(rows)
            if kind:
                row = ['resolve', index, index - number(), index - number(), number()]
            else:
                row = ['axiom', index]
            clause = []
            literal = 0
            for _ in range(number()):
                value = number()
                literal += -(value // 2) - 1 if value % 2 else value // 2
                clause.append(literal)
            rows.append([*row, clause])
        assert pos == end
        assert int.from_bytes(data[pos:pos + 4], 'little') == zlib.crc32(data[start:pos])
        pos += 4
    assert pos + 4 == len(data)
    interpret(rows)
    return rows
