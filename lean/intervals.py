"""Generate and check finite Lean proofs for Lucas--Lehmer tests.

Run with Python 3.10 or newer. An installed gmpy2 substantially speeds up
generation. The files contain literal checkpoints, not assumed results.
Run from a copy of the distribution with the relative directory structure
intact. Use a separate build directory with adequate free space.

  python intervals.py BUILD --through 65536 --jobs 2
  python intervals.py BUILD --through 216092 --reduce --jobs 1
  python intervals.py BUILD --through 216092 --jobs 1

Bounds are exclusive. The first command proves the first four counts
and the exact list through 65535. The second also proves all listed
positives and verifies all supplied proper divisors. It leaves 1822
explicit tests as premises for the full list. The third checks every
test, deriving the exact list without those premises.
The separate --triple option checks only 86243, 110503 and 132049
and proves the restriction on all multipliers in the next interval.
This option requires Mathlib when Lean is invoked.
--last checks [163794,216092) independently of the earlier intervals.
--restart uses only [85936,86296) for the change in the gcd residue.
--generate-only writes source without invoking Lean.
--check-only recompiles sources from a previous generation. It checks
each new declaration and uses a fresh directory for object files.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
from pathlib import Path
import csv
from math import isqrt
import os
import re
import subprocess
import time

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int

ROOT = Path(__file__).resolve().parent
DIVISORS = ROOT.parent / 'source' / 'products' / 'divisors.csv'
LIMITS = [65536, 132050, 163794, 216092]
POSITIVES = {521, 607, 1279, 2203, 2281, 3217, 4253, 4423, 9689, 9941,
             11213, 19937, 21701, 23209, 44497, 86243, 110503, 132049, 216091}
BASE = ['ZhouCounts', 'ProductCount', 'PrimeArithmetic', 'MersenneGauss',
        'QuadraticLL', 'Batch', 'Early', 'Fold', 'Steps', 'Segments', 'Initial', 'Screen']
ENDPOINT_BASE = ['Dyadic', 'ZhouProduct', 'Mask', 'Orbit', 'EndpointPeriod',
                 'EndpointDyadic', 'EndpointCollision']
TRIPLE = (86243, 110503, 132049)
MODULUS_BASE = ['ExponentProducts', 'PrimeTail', 'FactorCongruence', 'FiniteModuli',
                'ThreeExponents']
FLAGS = dict(creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS) if os.name == 'nt' else {}


def write(f, s):
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(s, encoding='utf-8', newline='\n')


def header(end):
    return f"""set_option exponentiation.threshold {end}
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
namespace Certificate
"""


def prove_exponent(folder, p):
    """The generated Lean kernel checks every step from 4 through step p-2."""
    end = 65536 if p < 65536 else 132050 if p < 132050 else 216092
    steps = 1024 if p < 132050 else 768
    m = (mpz(1) << p) - 1
    x = mpz(4)
    name, prev = f'init{p}', '4'
    out = ['import Steps\n', header(end),
           f'private theorem init{p} : Early.residue (Zhou.M {p}) 0 = 4 := Steps.start (by decide)\n']
    for j in range(0, p-2, steps):
        k = min(steps, p-2-j)
        for _ in range(k):
            a = x*x-2
            x = (a & m) + (a >> p)
            if x >= m:
                x -= m
        if not 0 <= x < m:
            raise ArithmeticError(p)
        token, label = f'r{p}_{j+k}', f'h{p}_{j+k}'
        out += [f'private def {token} : Nat := 0x{int(x):x}\n',
                f'private theorem {label} : Early.residue (Zhou.M {p}) {j+k} = {token} :=\n',
                f'  @Fold.checkpoint {p} {prev} {token} {j} {k} (by decide) {name} (by decide +kernel)\n']
        name, prev = label, token
    if (x == 0) != (p in POSITIVES):
        raise ArithmeticError(f'Unexpected Lucas--Lehmer result at {p}')
    result = str(x == 0).lower()
    out += [f'theorem ll{p} : Zhou.hit {p} = {result} :=\n',
            f'  @Steps.finish {p} {prev} {result} (by decide) {name} (by decide +kernel)\n',
            f'#print axioms ll{p}\nend Certificate\n']
    write(folder / f'Test{p}.lean', ''.join(out))
    return p, x == 0


def read_factors(file):
    hints = {}
    with file.open(encoding='ascii', newline='') as inp:
        for r in csv.DictReader(inp):
            p, q = int(r['p']), int(r['q'])
            if (p in hints or p in POSITIVES or not 257 <= p < 216092
                or not 1 < q < 2**p-1 or pow(2, p, q) != 1
                or any(p % i == 0 for i in range(2, isqrt(p)+1))):
                raise ValueError(f'Invalid factor row for exponent {p}')
            hints[p] = q
    if len(hints) != 16822:
        raise ValueError('Unexpected factor count')
    return hints


def hint(p, factors):
    for i in range(2, isqrt(p)+1):
        if p % i == 0:
            return i
    return factors.get(p, 0)


def combine(parts):
    text = []
    while len(parts) > 1:
        new = []
        for (left, a, m, u), (right, b, n, v) in zip(parts[::2], parts[1::2]):
            if a+m != b:
                raise ValueError((left, right))
            name = f'joined{a}x{m+n}'
            text.append(f"""
theorem {name} : Segments.seg {a} {m+n} = {u+v} :=
  @Segments.join {a} {m} {n} {u} {v} {left} {right}
""")
            new.append((name, a, m+n, u+v))
        parts = new + parts[2*len(new):]
    return ''.join(text), parts[0]


def write_counts(folder, start, end, hints):
    """The retained list, every rejection and all joins are checked in Lean."""
    segments, parts = [], []
    for off in range(0, end-start, 1024):
        a = start+off
        block = hints[off:off+1024]
        s = 'import Segments\n' + ''.join(f'import Test{a+i}\n' for i, v in enumerate(block) if v == 0)
        s += header(end)
        rows = []
        for j in range(0, len(block), 64):
            ws = block[j:j+64]
            xs = [a+j+i for i, v in enumerate(ws) if v == 0]
            c = sum(p in POSITIVES for p in xs)
            chain = 'Segments.nil'
            for p in reversed(xs):
                chain = f'(Segments.step ll{p} {chain})'
            s += f"""
theorem part{a+j} : Segments.seg {a+j} {len(ws)} = {c} :=
  Segments.checked (ws := {ws}) (xs := {xs})
    (by decide +kernel) (by decide +kernel)
    {chain}
"""
            rows.append((f'part{a+j}', a+j, len(ws), c))
        joins, part = combine(rows)
        s += joins + f'\n#print axioms {part[0]}\nend Certificate\n'
        segments.append(f'Segment{a}')
        write(folder / f'Segment{a}.lean', s)
        parts.append(part)
    joined, (name, a, n, count) = combine(parts)
    if (a, n, count) != (start, end-start, {65536:15,132050:3,163794:0,216092:1}[end]):
        raise ArithmeticError((start, end, count))
    combined = ''.join(f'import {k}\n' for k in segments) + header(end) + joined
    combined += f'\ntheorem through{end} : Segments.seg {start} {n} = {count} := {name}\n'
    combined += f'#print axioms through{end}\n'
    if end == 65536:
        combined += f"""
theorem block_three : Zhou.count 3 = 15 := Segments.third {name}
theorem first_four : ∀ j, j ≤ 3 → Zhou.count j = Zhou.target j := Segments.four {name}
#print axioms block_three
#print axioms first_four
"""
    combined += 'end Certificate\n'
    write(folder / f'Through{end}.lean', combined)
    return segments


def positive_chain(ps):
    chain = 'Segments.nil'
    for p in reversed(ps):
        chain = f'(Segments.step ll{p} {chain})'
    return chain


def write_exact(folder, end):
    """Combine the checked totals with the individual positive certificates."""
    rows = LIMITS[:LIMITS.index(end)+1]
    ps = sorted(p for p in POSITIVES if p < end)
    code = 'import Initial\n' + ''.join(f'import Through{k}\n' for k in rows)
    code += header(end)
    total = 'through65536'
    if end > 65536:
        rest = 'through132050'
        count, last = 3, 132050
        for k in rows[2:]:
            added = int(k == 216092)
            rest = (f'(@Segments.join 65537 {last-65537} {k-last} {count} {added}'
                    f' {rest} through{k})')
            last, count = k, count+added
        total = f'(@Initial.across_endpoint {end-65537} {count} through65536 {rest})'
    code += f"""
theorem exact{end} (p : Nat) :
    (3 ≤ p ∧ p < {end} ∧ Zhou.hit p = true) ↔ p ∈ Initial.small ++ {ps} :=
  @Initial.full_list {end-257} {ps}
    (by decide +kernel) (by decide +kernel)
    {total}
    {positive_chain(ps)} p

#print axioms exact{end}
end Certificate
"""
    write(folder / f'Exact{end}.lean', code)


def write_endpoint(folder):
    """Give the two endpoint gcd residues with their count hypothesis discharged."""
    write(folder / 'Endpoint65536.lean', """import Through65536
import EndpointCollision

namespace Certificate

theorem endpoint_collision : EndpointCollision.Collision :=
  EndpointCollision.collision through65536

#print axioms endpoint_collision
end Certificate
""")


def join_screens(parts):
    text = []
    while len(parts) > 1:
        new = []
        for (left, a, m, xs, rs), (right, b, n, ys, ss) in zip(parts[::2], parts[1::2]):
            if a+m != b:
                raise ValueError((left, right))
            name = f'screen{a}x{m+n}'
            text.append(f"""
theorem {name} : Screen.block {a} {m+n} {xs+ys} {rs+ss} :=
  Screen.join {left} {right}
""")
            new.append((name, a, m+n, xs+ys, rs+ss))
        parts = new + parts[2*len(new):]
    return ''.join(text), parts[0]


def write_reduction(folder, end, hints):
    """Above 65536 verify all rejections and all positives. Leave other tests explicit."""
    if end <= 65536 or len(hints) != end-65537:
        raise ValueError(end)
    parts, modules = [], []
    for off in range(0, len(hints), 1024):
        a = 65537+off
        block = hints[off:off+1024]
        code = 'import Screen\n'
        code += ''.join(f'import Test{p}\n' for p in sorted(POSITIVES) if a <= p < a+len(block))
        code += header(end)
        rows = []
        for j in range(0, len(block), 64):
            ws = block[j:j+64]
            xs = [a+j+i for i, hint_ in enumerate(ws) if hint_ == 0]
            ps = [p for p in xs if p in POSITIVES]
            rs = [p for p in xs if p not in POSITIVES]
            code += f"""
theorem pass{a+j} : Screen.block {a+j} {len(ws)} {ps} {rs} :=
  Screen.separate (ws := {ws}) (xs := {xs})
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    {positive_chain(ps)}
"""
            rows.append((f'pass{a+j}', a+j, len(ws), ps, rs))
        body, part = join_screens(rows)
        code += body + f'\n#print axioms {part[0]}\nend Certificate\n'
        modules.append(f'Sieve{a}')
        write(folder / f'Sieve{a}.lean', code)
        parts.append(part)
    joined, (name, a, n, ps, rs) = join_screens(parts)
    if (a, n) != (65537, end-65537) or ps != sorted(p for p in POSITIVES if a <= p < end):
        raise ArithmeticError((a, n, ps))
    imports = 'import Exact65536\n' + ''.join(f'import {k}\n' for k in modules)
    all_ps = sorted(p for p in POSITIVES if p < end)
    text = imports + header(end) + joined + f"""
def remaining{end} : List Nat := {rs}

theorem remaining_size{end} : remaining{end}.length = {len(rs)} := by decide +kernel

theorem remaining_order{end} :
    (∀ p ∈ remaining{end}, 65536 < p) ∧ remaining{end}.Pairwise (· < ·) :=
  Screen.increasing (by decide +kernel)

theorem reduction{end} (p : Nat) :
    (3 ≤ p ∧ p < {end} ∧ Zhou.hit p = true) ↔
      p ∈ Initial.small ++ {all_ps} ∨ (p ∈ remaining{end} ∧ Zhou.hit p = true) :=
  Screen.join (Screen.first exact65536) {name} p

theorem finish{end} (h : ∀ p ∈ remaining{end}, Zhou.hit p = false) (p : Nat) :
    (3 ≤ p ∧ p < {end} ∧ Zhou.hit p = true) ↔ p ∈ Initial.small ++ {all_ps} :=
  Screen.complete (a := 3) (n := {end-3}) reduction{end} h p

#print axioms remaining_size{end}
#print axioms remaining_order{end}
#print axioms reduction{end}
#print axioms finish{end}
end Certificate
"""
    write(folder / f'Reduction{end}.lean', text)
    return modules


def lean_environment():
    return dict(os.environ, ELAN_TOOLCHAIN=(ROOT / 'lean-toolchain').read_text(encoding='ascii').strip())


def check(name, source, out, lean, deps=()):
    env = dict(lean_environment(), LEAN_PATH=os.pathsep.join(map(str, [out, *deps])))
    target = out / (name + '.olean')
    cmd = [lean, '-j1', '-s', '65536', '-DElab.async=false', '-o', str(target), name + '.lean']
    test = subprocess.run(cmd, cwd=source, env=env, capture_output=True, **FLAGS)
    log = (test.stdout+test.stderr).decode('utf-8', 'replace')
    write(out / (name + '.txt'), log)
    reports = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", log)
    expected = (source / (name + '.lean')).read_text(encoding='utf-8').count('#print axioms ')
    if (test.returncode or not target.is_file() or not reports or len(reports) != expected
            or re.search(r'\b(?:warning|error):', log)):
        raise RuntimeError((name, test.returncode, log[:1500]))
    for theorem, ax in reports:
        if {a.strip() for a in ax.split(',')} - {'propext', 'Classical.choice', 'Quot.sound', ''}:
            raise RuntimeError((name, theorem, ax))
    return name


def check_batch(names, jobs, folder, out, lean):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        fs = [pool.submit(check, name, folder, out, lean) for name in names]
        for i, f in enumerate(as_completed(fs), 1):
            name = f.result()
            if i % 25 == 0 or i == len(fs):
                print('Checked', i, 'of', len(fs), name, flush=True)


def generate_batch(ps, jobs, folder):
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        tests = [pool.submit(prove_exponent, folder, p) for p in sorted(ps, reverse=True)]
        for i, f in enumerate(as_completed(tests), 1):
            p, hit = f.result()
            if hit or i % 25 == 0 or i == len(tests):
                print('Generated', i, 'of', len(tests), p, hit, flush=True)


def write_triple(folder):
    """The three individual prime values suffice, with no completeness assumption."""
    write(folder / 'Modulus.lean', """import ThreeExponents
import Test86243
import Test110503
import Test132049

namespace Certificate

theorem interval_modulus {m : ℕ} {c : ZMod m} (hm : Odd m) :
    (∀ p, 65536 < p → p < 2^32 → Zhou.hit p = true →
       ExponentProducts.Matches 2 c p) ↔ c = 2 ∧ m ∣ 945 :=
  ExponentProducts.interval ll86243 ll110503 ll132049 hm

#print axioms interval_modulus
end Certificate
""")


def prove_triple(folder, out, lean, deps):
    for name in MODULUS_BASE:
        check(name, ROOT, out, lean, deps)
        print('Checked', name, flush=True)
    check('Modulus', folder, out, lean, deps)
    print((out / 'Modulus.txt').read_text(encoding='utf-8'), flush=True)


def write_last(folder):
    """Membership on the last interval alone, independent of every earlier count."""
    write(folder / 'Last.lean', """import Through216092
import Initial

namespace Certificate

theorem last (p : Nat) :
    (163794 ≤ p ∧ p < 216092 ∧ Zhou.hit p = true) ↔ p = 216091 := by
  have h := @Initial.exact_segment 163794 52298 [216091] (by decide) (by decide)
    through216092 (Segments.step ll216091 Segments.nil) p
  simpa only [List.mem_singleton] using h

#print axioms last
end Certificate
""")


def write_restart(folder, hints):
    """A single block. The count before the two short endpoints cancels."""
    start, end = 85936, 86296
    ps = [start+i for i, hint_ in enumerate(hints) if not hint_]
    if len(hints) != end-start or ps != [86239, 86243]:
        raise ValueError(ps)
    code = 'import Restart\nimport Test86239\nimport Test86243\n' + header(end)
    rows = []
    for j in range(0, len(hints), 64):
        ws = hints[j:j+64]
        xs = [start+j+i for i, hint_ in enumerate(ws) if not hint_]
        c = int(86243 in xs)
        code += f"""
theorem portion{start+j} : Segments.seg {start+j} {len(ws)} = {c} :=
  Segments.checked (ws := {ws}) (xs := {xs})
    (by decide +kernel) (by decide +kernel) {positive_chain(xs)}
"""
        rows.append((f'portion{start+j}', start+j, len(ws), c))
    joins, (name, a, n, c) = combine(rows)
    if (a, n, c) != (85936, 360, 1):
        raise ArithmeticError((a, n, c))
    code += joins + f"""
theorem restart_count : Segments.seg 85936 360 = 1 := {name}

theorem restart_collision : Restart.Collision :=
  Restart.collision restart_count

#print axioms restart_count
#print axioms restart_collision
end Certificate
"""
    write(folder / 'RestartCheck.lean', code)


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument('build', type=Path)
    scope = cli.add_mutually_exclusive_group()
    scope.add_argument('--through', type=int, choices=LIMITS)
    scope.add_argument('--triple', action='store_true',
                       help='Prove the count-modulus result from just three prime values.')
    scope.add_argument('--last', action='store_true', help='Check the last interval alone.')
    scope.add_argument('--restart', action='store_true', help='Check the restarted endpoint example.')
    cli.add_argument('--mathlib', type=Path, help='Mathlib checkout for the modulus proof. '
                     'With --through 132050 or higher, also run that proof.')
    cli.add_argument('--jobs', type=int, default=1)
    cli.add_argument('--reduce', action='store_true',
                     help='Above 65536 leave only the unlisted survivors as explicit tests.')
    cli.add_argument('--lean', default='lean')
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--generate-only', action='store_true')
    group.add_argument('--check-only', action='store_true')
    args = cli.parse_args()
    if (args.triple or args.last or args.restart) and args.reduce:
        cli.error('Use --reduce only with --through.')
    args.through = args.through or 65536
    if args.mathlib and not args.triple and args.through < 132050:
        cli.error('The modulus proof needs --triple or an endpoint of at least 132050.')
    modulus = args.triple or bool(args.mathlib)
    if modulus and not args.generate_only:
        from check import paths
        deps = paths((args.mathlib or ROOT / '.lake' / 'packages' / 'mathlib').resolve())
    if os.path.dirname(args.lean):
        args.lean = str(Path(args.lean).resolve())
    if args.jobs < 1:
        cli.error('Use a positive number of jobs.')
    work = args.build.resolve()
    if work.is_relative_to(ROOT):
        cli.error('Use a separate directory outside the Lean sources.')
    folder = work / 'certificates'
    folder.mkdir(parents=True, exist_ok=True)
    factors = {} if args.triple else read_factors(DIVISORS)
    if args.triple:
        required = list(TRIPLE)
    elif args.last or args.restart:
        start, end = (163794, 216092) if args.last else (85936, 86296)
        hints = [hint(i, factors) for i in range(start, end)]
        required = [start+i for i, v in enumerate(hints) if not v]
        if len(required) != (657 if args.last else 2):
            raise ArithmeticError((start, end, len(required)))
    else:
        required = [i for i in range(257, args.through)
                    if (not args.reduce or i < 65536 or i in POSITIVES) and hint(i, factors) == 0]
    if args.check_only:
        missing = [i for i in required if not (folder / f'Test{i}.lean').is_file()]
        if missing:
            cli.error(f'{len(missing)} test sources missing, first exponent {missing[0]}. '
                      'Use --generate-only for the selected endpoint and mode first.')
    if not args.generate_only:
        out = work / ('kernel-' + str(time.time_ns()))
        out.mkdir()
        version = subprocess.check_output([args.lean, '--version'], cwd=ROOT, env=lean_environment(), text=True)
        if 'version 4.29.1,' not in version and 'version 4.29.1 ' not in version:
            raise ValueError(version)
        print(version.strip(), flush=True)
        base = BASE[:-2] if args.triple else BASE if args.last else BASE + ENDPOINT_BASE
        if args.restart:
            base = base + ['RestartPeriod', 'Restart']
        for k in base:
            check(k, ROOT, out, args.lean)
    if modulus:
        write_triple(folder)
    if args.triple:
        if not args.check_only:
            generate_batch(TRIPLE, args.jobs, folder)
        if not args.generate_only:
            check_batch([f'Test{p}' for p in TRIPLE], args.jobs, folder, out, args.lean)
            prove_triple(folder, out, args.lean, deps)
        return
    if args.last or args.restart:
        if not args.check_only:
            generate_batch(required, args.jobs, folder)
        if args.last:
            segments = write_counts(folder, start, end, hints)
            write_last(folder)
            totals = ['Through216092', 'Last']
        else:
            segments = []
            write_restart(folder, hints)
            totals = ['RestartCheck']
        if not args.generate_only:
            check_batch([f'Test{p}' for p in reversed(required)], args.jobs, folder, out, args.lean)
            check_batch(segments, args.jobs, folder, out, args.lean)
            for name in totals:
                check(name, folder, out, args.lean)
                print((out / (name + '.txt')).read_text(encoding='utf-8'), flush=True)
        return
    start = 257
    tail_hints = []
    for end in LIMITS:
        hints = [hint(i, factors) for i in range(start, end)]
        ps = [i+start for i, d in enumerate(hints) if d == 0]
        if len(ps) != {65536:590, 132050:771, 163794:398, 216092:657}[end]:
            raise ValueError((start, end, len(ps)))
        if args.reduce and start > 65536:
            tail_hints.extend(hints)
            ps = [p for p in ps if p in POSITIVES]
        print(f'[{start},{end}): {len(ps)} residues', flush=True)
        if not args.check_only:
            generate_batch(ps, args.jobs, folder)
        if not args.generate_only and ps:
            check_batch([f'Test{p}' for p in reversed(ps)], args.jobs, folder, out, args.lean)
        if args.reduce and start > 65536:
            if end < args.through:
                start = end
                continue
            segments = write_reduction(folder, end, tail_hints)
            totals = [f'Reduction{end}']
        else:
            segments = write_counts(folder, start, end, hints)
            write_exact(folder, end)
            totals = [f'Through{end}', f'Exact{end}']
            if end == 65536:
                write_endpoint(folder)
                totals.append('Endpoint65536')
        if not args.generate_only:
            check_batch(segments, args.jobs, folder, out, args.lean)
            for name in totals:
                check(name, folder, out, args.lean)
                print((out / (name + '.txt')).read_text(encoding='utf-8'), flush=True)
        if end == args.through:
            break
        start = 65537 if end == 65536 else end
    if modulus and not args.generate_only:
        prove_triple(folder, out, args.lean, deps)


if __name__ == '__main__':
    main()
