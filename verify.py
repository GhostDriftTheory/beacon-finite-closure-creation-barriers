"""Independent finite oracle accompanying the Lean proof package, NOT empirical cost data.
All weights, worlds, and research graphs are synthetic. Python 3 standard library only.
"""
from itertools import product, combinations
from collections import deque
import json


def subsets(n):
    return range(1 << n)


def sub(a, b):
    return (a & b) == a


def weight(mask, ws):
    return sum(w for i, w in enumerate(ws) if mask & (1 << i))


def min_blocks(n, feasible, old):
    """Minimal frozen subsets incompatible with all feasible assignments."""
    blocked = {s for s in subsets(n) if not any(((y ^ old) & s) == 0 for y in feasible)}
    return sorted(s for s in blocked if all((s ^ (1 << i)) not in blocked for i in range(n) if s & (1 << i)))


def hits(mask, blocks):
    return all(mask & s for s in blocks)


def direct_min(feasible, old, perm, ws):
    return min((weight(y ^ old, ws) for y in feasible if sub(y ^ old, perm)), default=None)


def dual_min(n, blocks, perm, ws):
    return min((weight(s, ws) for s in subsets(n) if sub(s, perm) and hits(s, blocks)), default=None)


def exhaustive_dual():
    count = 0
    for n in range(1, 4):
        ws_cases = [tuple(range(1, n+1)), (0,)*n]
        for family in subsets(1 << n):
            good = [x for x in subsets(n) if family & (1 << x)]
            for old in subsets(n):
                blocks = min_blocks(n, good, old)
                for perm in subsets(n):
                    for ws in ws_cases:
                        d = direct_min(good, old, perm, ws)
                        h = dual_min(n, blocks, perm, ws)
                        assert d == h, (n, good, old, perm, ws, d, h)
                        count += 1
    return count


def graph_reachable(vertices, edges, initial):
    reached = {initial}
    q = deque([initial])
    while q:
        u = q.popleft()
        for a,b in edges:
            if u == a and b not in reached:
                reached.add(b); q.append(b)
    return reached


def exhaustive_cuts():
    n = 3
    vertices = list(range(n))
    all_edges = [(a,b) for a in vertices for b in vertices if a != b]
    count = 0
    for mask in subsets(len(all_edges)):
        edges = [e for i,e in enumerate(all_edges) if mask & (1 << i)]
        for start in vertices:
            reached = graph_reachable(vertices, edges, start)
            for targets_mask in subsets(n):
                targets = {i for i in vertices if targets_mask & (1<<i)}
                bad = not (reached & targets)
                cuts = []
                for s in subsets(n):
                    S = {i for i in vertices if s & (1<<i)}
                    if start in S and not (S & targets) and all(a not in S or b in S for a,b in edges):
                        cuts.append(S)
                assert bad == bool(cuts)
                count += 1
    return count


def robust_example(n):
    assert n >= 2
    full = (1<<n)-1
    gs = [{1<<i,full} for i in range(n)]
    intersection = set.intersection(*gs)
    local = [direct_min(g,0,full,(1,)*n) for g in gs]
    robust = direct_min(intersection,0,full,(1,)*n)
    blocks = min_blocks(n,intersection,0)
    assert local == [1]*n and robust == n and blocks == [1<<i for i in range(n)]
    assert direct_min(intersection,0,full^1,(1,)*n) is None
    return {"n":n,"local_costs":local,"robust_cost":robust,"minimal_blocks":blocks,"one_component_frozen":None}


def parity_cases():
    # Triangle x0=x1, x1=x2, x2!=x0. All unary projections full; no solution.
    rels = [(0,1,0),(1,2,0),(2,0,1)]
    local = [{(a,b) for a,b in product(range(2),repeat=2) if a^b == parity} for _,_,parity in rels]
    assert all({a for a,b in R} == {0,1} == {b for a,b in R} for R in local)
    def solve(rs): return [x for x in product(range(2),repeat=3) if all(x[i]^x[j]==p for i,j,p in rs)]
    assert solve(rels) == []
    assert len(solve(rels[:2])) == 2
    assert all(len(solve([r for j,r in enumerate(rels) if j!=i])) == 2 for i in range(3))
    return {"triangle_solutions":0,"tree_solutions":2,"each_two_constraints_solutions":2}


def path_cases():
    # Endpoint feasibility is not path feasibility. Vertices encode 00,01,11 as 0,1,3.
    tech = [(0,1),(1,3)]
    org = [(0,1)]
    assert 3 in graph_reachable([0,1,3],tech,0)
    assert 3 not in graph_reachable([0,1,3],org,0)
    assert direct_min({3},0,3,(1,1))==2
    # A new authorization may be acquired; if states omit it, reachability is misrepresented.
    # State = (design, permission_granted). Approval changes permission, not design.
    s0=(0,False); s1=(0,True); s2=(1,True); s3=(3,True)
    extended=[(s0,s1),(s1,s2),(s2,s3)]
    assert s3 in graph_reachable([s0,s1,s2,s3],extended,s0)
    # Same final goal but no common path before additional information.
    a=[(0,1),(1,3)]; b=[(0,2),(2,3)]
    assert all(3 in graph_reachable(range(4),e,0) for e in [a,b])
    assert 3 not in graph_reachable(range(4),set(a)&set(b),0)
    return {"endpoint_cost":2,"technical_reachable":True,"restricted_reachable":False,"approval_extended_reachable":True,"each_world_has_path_but_no_common_path":True}


def lean_code_only(text):
    """Remove nested block/line comments and strings before a conservative token check."""
    out, i, depth, in_string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1; i += 2
            elif text.startswith('-/', i):
                depth -= 1; i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif in_string:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                in_string = False; i += 1
            else:
                out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i):
            depth = 1; i += 2; out.append(' ')
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
            out.append(' ')
        elif text[i] == '"':
            in_string = True; i += 1; out.append(' ')
        else:
            out.append(text[i]); i += 1
    if depth or in_string:
        raise ValueError('Unterminated Lean comment or string')
    return ''.join(out)


def source_checks(root):
    import re
    modules = {'Category', 'Repair', 'Paths', 'Discovery', 'Bridge'}
    actual = {p.stem for p in (root / 'CreationBarriers').glob('*.lean')}
    if actual != modules:
        raise AssertionError(f'Unexpected proof-module inventory: {actual}')
    entry = lean_code_only((root / 'CreationBarriers.lean').read_text())
    imports = set(re.findall(r'^import CreationBarriers\.(\w+)\s*$', entry, re.M))
    if imports != modules:
        raise AssertionError(f'Root does not import every proof module: {imports}')
    remainder = re.sub(r'^import CreationBarriers\.\w+\s*$', '', entry, flags=re.M)
    if remainder.strip():
        raise AssertionError('The root must contain only audited module imports; put declarations in a proof module')
    forbidden = re.compile(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe)\b')
    for path in [root / 'CreationBarriers.lean', root / 'Audit.lean',
                 *sorted((root / 'CreationBarriers').glob('*.lean'))]:
        match = forbidden.search(lean_code_only(path.read_text()))
        if match:
            raise AssertionError(f'Forbidden proof-source token in {path.name}: {match.group()}')
    # The scanner is an extra guard; Audit.lean checks actual transitive proof dependencies.
    assert not forbidden.search(lean_code_only('/- /- sorry -/ axiom -/ "unsafe" -- admit\n theorem ok : True := by trivial'))
    assert forbidden.search(lean_code_only('example : False := by sorry'))
    assert forbidden.search(lean_code_only('example : True := by native_decide'))
    print('SOURCE CHECK PASS: seven Lean files; all five mathematical modules imported; forbidden proof tokens absent.', flush=True)


def dependency_checks(root):
    import subprocess
    manifest = json.loads((root / 'lake-manifest.json').read_text())
    expected = {
        'mathlib': 'c44e0c8ee63ca166450922a373c7409c5d26b00b',
        'responsibility-os-mathematical-foundations': '47d02c898fde3922367d497beaf49f1b39839d22',
    }
    for p in manifest['packages']:
        if p['type'] != 'git' or len(p['rev']) != 40:
            raise AssertionError('Every dependency must have a full immutable Git revision')
        name = p['name'].strip('«»')
        folder = root / '.lake' / 'packages' / name
        rev = subprocess.check_output(['git', '-C', str(folder), 'rev-parse', 'HEAD'], text=True).strip()
        if rev != p['rev']:
            raise AssertionError(f'Dependency revision drift: {name}: {rev}')
        # Tracked source changes would make the pinned revision claim misleading.
        subprocess.run(['git', '-C', str(folder), 'diff', '--exit-code', 'HEAD', '--'], check=True,
                       stdout=subprocess.DEVNULL)
        if name in expected and rev != expected[name]:
            raise AssertionError(f'Unexpected direct dependency: {name}')
        print(f'DEPENDENCY {name} {rev}', flush=True)
    seen = {p['name'].strip('«»') for p in manifest['packages']}
    if not set(expected) <= seen:
        raise AssertionError('A required public dependency is missing')


def run_command(command, root):
    import subprocess
    import shlex
    print('$ ' + shlex.join(command), flush=True)
    subprocess.run(command, cwd=root, check=True)


def finite_oracles():
    # Contradictory requirements and zero cost must not be conflated.
    assert direct_min([], 0, 3, (0, 0)) is None
    assert direct_min([3], 0, 3, (0, 0)) == 0
    assert min_blocks(2, [], 0) == [0]
    assert dual_min(2, [0], 3, (0, 0)) is None
    # Overlapping blocked subsets do not yield an additive two-unit lower bound.
    assert direct_min([2], 0, 7, (1, 1, 1)) == 1
    assert all((2 & s) for s in (3, 6))
    dual = exhaustive_dual()
    cuts = exhaustive_cuts()
    assert dual == 33312 and cuts == 1536
    data = {
        'status': 'PASS; synthetic finite oracle, not empirical R&D cost measurements',
        'weighted_duality_comparisons': dual,
        'closed_cut_comparisons': cuts,
        'parity': parity_cases(),
        'robust_examples': [robust_example(n) for n in range(2, 9)],
        'path_examples': path_cases(),
        'empty_zero_and_overlap_boundaries': 'PASS',
    }
    print(json.dumps(data, ensure_ascii=False, indent=2), flush=True)


def main():
    import argparse
    import platform
    from pathlib import Path
    parser = argparse.ArgumentParser(description='Lean build, fail-closed axiom audit, and independent finite oracles')
    parser.add_argument('--oracle-only', action='store_true', help='Run ONLY finite Python checks; does not verify Lean')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    print('PLATFORM ' + platform.platform(), flush=True)
    print('PYTHON ' + platform.python_version(), flush=True)
    if not args.oracle_only:
        source_checks(root)
        if (root / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.19.0':
            raise AssertionError('The delivered toolchain must remain pinned to Lean 4.19.0')
        run_command(['lake', 'env', 'lean', '--version'], root)
        run_command(['lake', '--wfail', 'build'], root)
        dependency_checks(root)
        run_command(['lake', 'env', 'lean', '-DwarningAsError=true', 'CreationBarriers.lean'], root)
        run_command(['lake', 'env', 'lean', '-DwarningAsError=true', 'Audit.lean'], root)
    finite_oracles()
    if args.oracle_only:
        print('ORACLE-ONLY PASS: Lean build and audit were not executed.', flush=True)
    else:
        print('VERIFICATION PASS: build, source coverage, pinned revisions, kernel-axiom audit, and finite oracles.', flush=True)


if __name__ == '__main__':
    main()

