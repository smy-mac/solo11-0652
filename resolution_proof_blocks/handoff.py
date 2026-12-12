"""Archive handoff for RPB1 temporary-axiom commitments.

A handoff joins a main certificate whose final record is a derived empty
clause with one redemption candidate for every marked temporary clause that
the final dependency actually uses.  Usage is clause based: if the same
clause has several axiom IDs in the main certificate (one marked and one or
more unmarked copies), every main-closure occurrence of that clause is
replaced by the adopted supplement derivation, so an unmarked duplicate can
never survive as a permanent premise.

Each adopted candidate is the dependency closure of a derived record in an
ordinary RPB1 supplement; the merged result is one ordinary RPB1 package that
verifies with the stock ``verify`` command and whose final-ID ``slice`` is
the complete dependency proof (in the common case the slice is byte-identical
to the published archive).

All listed supplement files are fully decoded and checked even when they are
not part of the selected combination.  Combinations are enumerated in
request order; the first one whose exact encoded size fits the archive cap is
published.  Standard library only.
"""
from dataclasses import dataclass, field
import hashlib
import io
import os

from .core import Error, Proof, Step, encode, write_all
from .transport import atomic_output, open_source, read_binary


class HandoffError(Error):
    """A handoff rejection with a stable category and optional input label."""

    def __init__(self, category, detail=None, *, input=None, offset=None):
        self.input = input
        self.detail = detail
        super().__init__(category, offset)

    def __str__(self):
        text = f'handoff rejected: {self.category}'
        if self.input is not None:
            text += f' (input={self.input})'
        if self.offset is not None:
            text += f' at byte {self.offset}'
        if self.detail:
            text += f': {self.detail}'
        return text


@dataclass(frozen=True)
class Candidate:
    """One candidate redemption: ``derived`` is a step ID in ``file``."""

    file: str
    derived: int


@dataclass(frozen=True)
class HandoffRequest:
    main: str
    output: str
    cap: int
    temps: tuple
    candidates: dict = field(default_factory=dict)


@dataclass
class LoadedFile:
    label: str
    path: str
    stat: os.stat_result
    proof: Proof

    @property
    def key(self):
        return (self.stat.st_dev, self.stat.st_ino)


@dataclass
class CandidateInfo:
    temp: int
    cand: Candidate
    loaded: LoadedFile
    clause: tuple
    closure: frozenset
    collisions: tuple
    eligible: bool
    reason: object = None
    reason_code: object = None


@dataclass(frozen=True)
class Commitment:
    clause: tuple
    temp: int
    info: CandidateInfo


@dataclass
class Plan:
    request: HandoffRequest
    main: LoadedFile
    main_closure: frozenset
    direct_temps: tuple
    promised: tuple
    infos: dict
    commitments: tuple
    proof: Proof
    data: bytes
    combo_sizes: list


def json_clause(clause):
    return '[' + ','.join(str(v) for v in clause) + ']'


def _wrap_input_error(label, exc):
    if isinstance(exc, HandoffError):
        return exc
    if isinstance(exc, Error):
        return HandoffError(exc.category, input=label, offset=exc.offset)
    return HandoffError('input_io', str(exc), input=label)


def load_rpb(label, path, cache):
    """Fully decode one RPB1 input, caching by file identity."""
    try:
        key = os.stat(path) if path != '-' else None
    except OSError as exc:
        raise HandoffError('input_io', str(exc), input=label) from None
    if key is not None:
        cache_key = (key.st_dev, key.st_ino)
        if cache_key in cache:
            return cache[cache_key]
    try:
        with open_source(path) as source:
            st = os.fstat(source.fileno())
            proof = read_binary(source)
    except (Error, OSError) as exc:
        raise _wrap_input_error(label, exc) from None
    loaded = LoadedFile(label, path, st, proof)
    if key is not None:
        cache[(st.st_dev, st.st_ino)] = loaded
    return loaded


def dependency_closure(proof, root):
    """Transitive parent IDs of ``root`` (same traversal as slice_proof)."""
    a = len(proof.axioms)
    total = a + len(proof.steps)
    if type(root) is not int or not 1 <= root <= total:
        raise Error('reference')
    visited = set()
    stack = [root]
    while stack:
        current = stack.pop()
        if current in visited:
            continue
        visited.add(current)
        if current > a:
            step = proof.steps[current - a - 1]
            stack.append(step.left)
            stack.append(step.right)
    return frozenset(visited)


def materialize(proof, visited):
    """Renumber a visited ID set into a standalone Proof plus old->new map."""
    a = len(proof.axioms)
    mapping = {}
    axioms = []
    steps = []
    for old in range(1, a + len(proof.steps) + 1):
        if old not in visited:
            continue
        mapping[old] = len(mapping) + 1
        if old <= a:
            axioms.append(proof.axioms[old - 1])
        else:
            step = proof.steps[old - a - 1]
            steps.append(Step(mapping[step.left], mapping[step.right],
                              step.pivot, step.clause))
    return Proof(tuple(axioms), tuple(steps), 0), mapping


def validate_request(request):
    if type(request.cap) is not int or isinstance(request.cap, bool) or request.cap < 0:
        raise HandoffError('request', 'cap must be a non-negative integer byte limit')
    temps = request.temps
    if type(temps) is not tuple or not 1 <= len(temps) <= 6:
        raise HandoffError('request', 'between 1 and 6 temporary axiom IDs are required')
    if any(type(t) is not int or isinstance(t, bool) for t in temps):
        raise HandoffError('request', 'temporary axiom IDs must be integers')
    if len(set(temps)) != len(temps):
        raise HandoffError('request', 'duplicate temporary axiom IDs')
    candidates = request.candidates
    if not isinstance(candidates, dict) or set(candidates) - set(temps):
        raise HandoffError('request', 'candidates must reference marked temporary IDs')
    for temp in temps:
        entries = candidates.get(temp, ())
        if not isinstance(entries, tuple) or len(entries) > 3:
            raise HandoffError('request',
                               f'at most 3 candidates for temporary axiom {temp}')
        for cand in entries:
            if not isinstance(cand, Candidate) or not cand.file or \
                    type(cand.derived) is not int or isinstance(cand.derived, bool) \
                    or cand.derived < 1:
                raise HandoffError('request',
                                  f'invalid candidate for temporary axiom {temp}')


def evaluate_candidates(request, main_loaded, cache):
    main = main_loaded.proof
    marked_clauses = {main.axioms[t - 1] for t in request.temps}
    infos = {}
    all_files = [main_loaded]
    for temp in request.temps:
        target = main.axioms[temp - 1]
        for cand in request.candidates.get(temp, ()):
            loaded = load_rpb(cand.file, cand.file, cache)
            all_files.append(loaded)
            proof = loaded.proof
            a = len(proof.axioms)
            total = a + len(proof.steps)
            # The named derived ID must denote a resolve record, not an axiom.
            if not a < cand.derived <= total:
                raise HandoffError(
                    'candidate_reference',
                    f'candidate derived ID {cand.derived} is not a derived step '
                    f'(supplement has {a} axioms and {len(proof.steps)} steps)',
                    input=cand.file)
            step = proof.steps[cand.derived - a - 1]
            closure = dependency_closure(proof, cand.derived)
            collisions = tuple(sorted({
                proof.axioms[old - 1]
                for old in closure if old <= a
                if proof.axioms[old - 1] in marked_clauses}))
            reasons = []
            codes = []
            if step.clause != target:
                codes.append('clause_mismatch')
                reasons.append('clause mismatch: derived record declares '
                               f'{json_clause(step.clause)} but temporary axiom {temp} is '
                               f'{json_clause(target)}')
            if collisions:
                codes.append('temporary_dependency')
                clauses = ', '.join(json_clause(c) for c in collisions)
                reasons.append('dependency axiom repeats a marked temporary clause '
                               f'[{clauses}]')
            reason_code = ','.join(codes) if codes else None
            info = CandidateInfo(temp, cand, loaded, step.clause, closure,
                                 collisions, not reasons, '; '.join(reasons) or None,
                                 reason_code)
            infos[(temp, cand)] = info
    return infos, all_files


def check_output_not_input(request, all_files):
    try:
        target_stat = os.stat(request.output)
    except FileNotFoundError:
        return
    except OSError as exc:
        raise HandoffError('output_io', str(exc), input=request.output) from None
    for loaded in all_files:
        if os.path.samestat(target_stat, loaded.stat):
            raise HandoffError('same_inode',
                               'output target is the same file as a handoff input',
                               input=request.output)


def build_product(main, main_closure, promised, selection):
    """Merge the main skeleton and chosen redemption closures into one Proof.

    ``selection`` maps each promised clause to the CandidateInfo chosen for it.
    """
    main_a = len(main.axioms)
    promised_set = set(promised)

    main_view, main_map = materialize(main, main_closure)
    main_new_to_old = {new: old for old, new in main_map.items()}

    # Every main-closure axiom carrying a promised clause is replaced: the
    # marked ID itself and any unmarked duplicate copy of the same clause.
    excluded = {
        old for old in main_closure
        if old <= main_a and main.axioms[old - 1] in promised_set}

    # Group adopted roots by supplement file identity so shared records of
    # one file (several candidate roots, overlapping closures) appear once.
    groups = []
    group_index = {}
    for clause in promised:
        info = selection[clause]
        key = info.loaded.key
        if key not in group_index:
            group_index[key] = len(groups)
            groups.append([info.loaded, set(), []])
        group = groups[group_index[key]]
        group[1].update(info.closure)
        group[2].append(clause)

    # ---- axiom numbering: unique clauses, deterministic source order ----
    axiom_order = []
    axiom_gid = {}

    def add_axiom(clause):
        if clause not in axiom_gid:
            axiom_gid[clause] = len(axiom_order) + 1
            axiom_order.append(clause)

    for old in range(1, main_a + len(main.steps) + 1):
        if old in main_closure and old <= main_a and old not in excluded:
            add_axiom(main.axioms[old - 1])

    group_views = []
    for loaded, visited_set, clauses in groups:
        proof = loaded.proof
        visited = frozenset(visited_set)
        view, vmap = materialize(proof, visited)
        for old in sorted(visited):
            if old <= len(proof.axioms):
                add_axiom(proof.axioms[old - 1])
        group_views.append((proof, view, vmap, clauses))

    total_axioms = len(axiom_order)
    steps_out = []
    root_gid = {}

    cursor = total_axioms
    for proof, view, vmap, clauses in group_views:
        a_view = len(view.axioms)
        local_gid = {}
        for idx, step in enumerate(view.steps):
            cursor += 1
            local_id = a_view + idx + 1
            local_gid[local_id] = cursor
            parents = []
            for parent in (step.left, step.right):
                if parent <= a_view:
                    parents.append(axiom_gid[view.axioms[parent - 1]])
                else:
                    parents.append(local_gid[parent])
            steps_out.append(Step(parents[0], parents[1], step.pivot, step.clause))
        for clause in clauses:
            info = selection[clause]
            root_view_id = vmap[info.cand.derived]
            root_gid[clause] = local_gid[root_view_id]

    # ---- main skeleton steps last: they reference the earlier roots ----
    main_a_view = len(main_view.axioms)
    main_local_gid = {}
    for idx in range(len(main_view.steps)):
        cursor += 1
        main_local_gid[main_a_view + idx + 1] = cursor

    for idx, step in enumerate(main_view.steps):
        parents = []
        for parent in (step.left, step.right):
            if parent <= main_a_view:
                old = main_new_to_old[parent]
                clause = main.axioms[old - 1]
                if old in excluded:
                    parents.append(root_gid[clause])
                else:
                    parents.append(axiom_gid[clause])
            else:
                parents.append(main_local_gid[parent])
        steps_out.append(Step(parents[0], parents[1], step.pivot, step.clause))

    final_gid = total_axioms + len(steps_out)
    proof = Proof(tuple(axiom_order), tuple(steps_out), final_gid)
    buffer = io.BytesIO()
    encode(proof, buffer)  # full re-check; raises Error on any defect
    return proof, buffer.getvalue()


def enumerate_combinations(keys, pools):
    """Yield selection dicts in key/pool request order (last key varies fastest)."""
    if not keys:
        yield {}
        return

    def recurse(index, chosen):
        if index == len(keys):
            yield dict(chosen)
            return
        key = keys[index]
        for info in pools[key]:
            chosen[key] = info
            yield from recurse(index + 1, chosen)
            del chosen[key]

    yield from recurse(0, {})


def plan_handoff(request):
    validate_request(request)
    cache = {}
    main_loaded = load_rpb(request.main, request.main, cache)
    main = main_loaded.proof
    main_a = len(main.axioms)
    for temp in request.temps:
        if not 1 <= temp <= main_a:
            raise HandoffError(
                'request',
                f'marked temporary axiom ID {temp} is not an axiom of the main '
                f'certificate (it has {main_a} axioms)', input=request.main)
    if main.status != 'verified_unsat':
        raise HandoffError(
            'main_final',
            'main certificate final record is not a derived empty clause '
            f"(status={main.status})", input=request.main)
    main_closure = dependency_closure(main, main.final)
    infos, all_files = evaluate_candidates(request, main_loaded, cache)
    check_output_not_input(request, all_files)

    direct_temps = tuple(t for t in request.temps if t in main_closure)

    # Distinct marked clauses in request order, with the marked IDs carrying
    # each clause.  A clause is promised when the final dependency contains
    # ANY axiom record with that clause (marked ID or unmarked duplicate).
    clause_order = []
    clause_temps = {}
    for temp in request.temps:
        clause = main.axioms[temp - 1]
        if clause not in clause_temps:
            clause_temps[clause] = []
            clause_order.append(clause)
        clause_temps[clause].append(temp)
    closure_clauses = {main.axioms[old - 1]
                       for old in main_closure if old <= main_a}
    promised = tuple(c for c in clause_order if c in closure_clauses)

    pools = {}
    missing = []
    for clause in promised:
        entries = [infos[(t, cand)]
                   for t in clause_temps[clause]
                   for cand in request.candidates.get(t, ())]
        eligible = [info for info in entries if info.eligible]
        pools[clause] = eligible
        if not eligible:
            if not entries:
                temps = ','.join(str(t) for t in clause_temps[clause])
                missing.append(f'promised clause {json_clause(clause)} '
                               f'(marked axiom ID(s) {temps}) has no candidate entries')
            else:
                reasons = '; '.join(
                    f"{info.cand.file}#{info.cand.derived}[{info.reason_code}]: {info.reason}"
                    for info in entries)
                missing.append(f'promised clause {json_clause(clause)}: {reasons}')
    if missing:
        raise HandoffError('no_redeemable', '; '.join(missing))

    combo_sizes = []
    selected = None
    selected_proof = None
    selected_data = None
    smallest = None
    for selection in enumerate_combinations(promised, pools):
        desc = {json_clause(c): (selection[c].cand.file, selection[c].cand.derived)
                for c in promised}
        try:
            proof, data = build_product(main, main_closure, promised, selection)
        except Error as exc:
            combo_sizes.append({'selection': desc, 'bytes': None, 'error': exc.category})
            continue
        size = len(data)
        combo_sizes.append({'selection': desc, 'bytes': size})
        if smallest is None or size < smallest[0]:
            smallest = (size, desc)
        if size <= request.cap and selected is None:
            selected = selection
            selected_proof = proof
            selected_data = data
            break

    if selected is None:
        if smallest is None:
            raise HandoffError('archive_budget',
                               'no redeemable combination could be encoded under RPB1 budgets')
        size, desc = smallest
        detail = (f'all {len(combo_sizes)} redeemable combination(s) exceed cap '
                  f'{request.cap} bytes; smallest is {size} bytes ({desc})')
        raise HandoffError('archive_budget', detail)

    commitments = tuple(Commitment(clause, selected[clause].temp, selected[clause])
                        for clause in promised)
    return Plan(request, main_loaded, main_closure, direct_temps, promised,
                infos, commitments, selected_proof, selected_data, combo_sizes)


def selection_report(plan):
    report = []
    for commitment in plan.commitments:
        info = commitment.info
        report.append({
            'temp_id': commitment.temp,
            'clause': list(commitment.clause),
            'supplement': str(info.cand.file),
            'derived_id': info.cand.derived,
            'supplement_record': list(info.clause),
        })
    return report


def execute_handoff(request, *, _before_replace=None):
    plan = plan_handoff(request)
    data = plan.data
    summary = {
        'status': plan.proof.status,
        'A': len(plan.proof.axioms),
        'S': len(plan.proof.steps),
        'final': plan.proof.final,
        'bytes': len(data),
        'cap': request.cap,
        'sha256': hashlib.sha256(data).hexdigest(),
        'direct_temps': list(plan.direct_temps),
        'selection': selection_report(plan),
    }

    def writer(sink):
        write_all(sink, data)

    atomic_output(request.output, plan.main.stat, writer, _before_replace)
    published = os.stat(request.output)
    if published.st_size != len(data):
        raise HandoffError('publication_size',
                           f'published size {published.st_size} != planned {len(data)}',
                           input=request.output)
    summary['published_bytes'] = published.st_size
    return summary
