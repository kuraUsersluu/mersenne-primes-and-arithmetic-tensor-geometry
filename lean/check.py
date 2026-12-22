"""Check the theorem files in dependency order with Lean 4.29.1.

Run from the lean directory. Only the Python standard library is needed.
  python check.py --std
  python check.py
  python check.py --mathlib /path/to/a/built/mathlib
  python check.py --only CandidateBound TreeEntropy
  python check.py --only EndpointProduct --niwa /path/to/MersenneRigidity.lean

The default Mathlib location is .lake/packages/mathlib. A fresh directory
holds all object files and diagnostic logs. The interval computations
have a separate driver, intervals.py.
"""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
FLAGS = dict(creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS) if os.name == 'nt' else {}
BASE = {'propext', 'Classical.choice', 'Quot.sound'}
REPORT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")


# Y. Niwa, Theorem 1.1. The source is supplied by the reader.
# https://github.com/k8-glitch/mersenne-rigidity/blob/c3a473ca809a99f2562e134c04d0b7efa60737d1/MersenneRigidity.lean
NIWA_HASH = '4ec04f6d0d43337e2ac96e7543045c381d2b2c9b8068e24bf7d699b0042361a2'
NIWA_LINK = """import MersenneRigidity
import EndpointProduct

namespace EndpointProduct

theorem niwa : Niwa := by
  intro p D E t hp ho hD hE hf ht hd he
  exact MersenneRigidity.mersenne_rigidity (p:=p) (D:=D) (E:=E) (t:=t)
    (Nat.prime_def.mpr hp) (Nat.odd_iff.mpr ho) hD hE hf ht hd he

theorem wider {a b : Nat} {ds : List Nat} (ha : 4 ≤ a) (hab : a ≤ b)
    (hb : ∀ d ∈ ds, d < 4*a) (hn : ds.Nodup)
    (he : ∀ d ∈ ds, a ≤ d ∧ d ≤ b ∧ PrimeArithmetic.Prime d) :
    Nat.gcd (ProductCount.R ds) (QuadraticLL.s b-2) =
      Nat.gcd (ProductCount.R ds) (QuadraticLL.s (a-1)-2) * ProductCount.R (ds.filter Zhou.hit) :=
  exact_product_of_niwa niwa ha hab hb hn he

theorem wider_quotient {a b : Nat} {ds : List Nat} (ha : 4 ≤ a) (hab : a ≤ b)
    (hb : ∀ d ∈ ds, d < 4*a) (hn : ds.Nodup)
    (he : ∀ d ∈ ds, a ≤ d ∧ d ≤ b ∧ PrimeArithmetic.Prime d) :
    Nat.gcd (ProductCount.R ds) (QuadraticLL.s b-2) /
      Nat.gcd (ProductCount.R ds) (QuadraticLL.s (a-1)-2) = ProductCount.R (ds.filter Zhou.hit) :=
  quotient_of_niwa niwa ha hab hb hn he

#print axioms niwa
#print axioms wider
#print axioms wider_quotient
end EndpointProduct
"""


def niwa_sources(path):
    """Check the specified revision before compiling the same bytes in the build directory."""
    if path.resolve().parent == ROOT:
        raise ValueError('Keep MersenneRigidity.lean outside the directory of paper modules.')
    data = path.read_bytes().replace(b'\r\n', b'\n')
    if hashlib.sha256(data).hexdigest() != NIWA_HASH:
        raise ValueError('Unexpected SHA-256 for the Niwa source. See Checking.md for the revision.')
    return {'MersenneRigidity': data.decode('utf-8'), 'NiwaLinked': NIWA_LINK}


def modules():
    sources = {p.stem: p.read_text(encoding='utf-8') for p in sorted(ROOT.glob('*.lean'))}
    graph, full = {}, set()
    for k, text in sources.items():
        graph[k] = set()
        for m in re.findall(r'^import\s+(\S+)', text, flags=re.M):
            if m in sources:
                graph[k].add(m)
            elif m.startswith('Mathlib.'):
                full.add(k)
            elif m != 'Std':
                raise ValueError(f'Unknown import in {k}: {m}')
    order = list(TopologicalSorter({k: sorted(v) for k, v in graph.items()}).static_order())
    for k in order:
        if any(d in full for d in graph[k]):
            full.add(k)
    return sources, graph, order, full


def paths(mathlib):
    if (mathlib / 'lean-toolchain').read_text().strip() != (ROOT / 'lean-toolchain').read_text().strip():
        raise ValueError('Mathlib and the papers require the same Lean version.')
    core = mathlib / '.lake' / 'build' / 'lib' / 'lean'
    if not (core / 'Mathlib').is_dir():
        raise ValueError('Compile Mathlib or fetch its cache before checking these files.')
    folders = [mathlib / '.lake' / 'packages', ROOT / '.lake' / 'packages']
    libs = [core]
    for folder in folders:
        if folder.is_dir():
            libs += [lib for lib in sorted(folder.glob('*/.lake/build/lib/lean'))
                     if lib.is_dir() and lib.parents[3].name != 'mathlib']
    return list(dict.fromkeys(libs))


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    subset = cli.add_mutually_exclusive_group()
    subset.add_argument('--std', action='store_true', help='Skip Mathlib and all modules depending on it.')
    subset.add_argument('--only', nargs='+', help='Check the named modules and their transitive dependencies.')
    cli.add_argument('--niwa', type=Path, metavar='FILE',
                     help="Also check the supplied proof of Niwa's theorem and the wider quotient.")
    cli.add_argument('--mathlib', type=Path, default=ROOT / '.lake' / 'packages' / 'mathlib')
    cli.add_argument('--build', type=Path, default=ROOT / '.lake' / 'checks')
    cli.add_argument('--lean', default='lean')
    args = cli.parse_args()
    extra = {}
    if args.niwa:
        if args.std:
            cli.error("The optional proof of Niwa's theorem requires Mathlib.")
        try:
            extra = niwa_sources(args.niwa)
        except (OSError, ValueError) as exc:
            cli.error(str(exc))
    if os.path.dirname(args.lean):
        args.lean = str(Path(args.lean).resolve())
    src, graph, order, full = modules()
    chosen = set(src)
    if args.std:
        chosen.difference_update(full)
    if args.only:
        chosen = set(args.only)
        if extra:
            chosen.add('EndpointProduct')
        if chosen - set(src):
            cli.error('No source for ' + ', '.join(sorted(chosen - set(src))))
        for k in reversed(order):
            if k in chosen:
                chosen.update(graph[k])
    if not chosen:
        cli.error('No modules selected.')
    order = [k for k in order if k in chosen]
    if extra:
        if extra.keys() & src.keys():
            cli.error('Keep MersenneRigidity.lean and NiwaLinked.lean outside the paper modules.')
        src.update(extra)
        order.extend(extra)
        full.update(extra)
        chosen.update(extra)
    version = subprocess.check_output([args.lean, '--version'], cwd=ROOT, text=True)
    if not re.search(r'\bversion 4\.29\.1(?:,|\s)', version):
        raise ValueError(version)
    print(version.strip(), flush=True)
    deps = paths(args.mathlib.resolve()) if full & chosen else []
    args.build.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(dir=args.build.resolve(), prefix='lean-'))
    print('Build directory', out, flush=True)
    for name, source in extra.items():
        (out / (name + '.lean')).write_text(source, encoding='utf-8', newline='\n')
    total, tally = 0, Counter()
    start = time.monotonic()
    for i, name in enumerate(order, 1):
        env = os.environ.copy()
        if name in extra:
            env['ELAN_TOOLCHAIN'] = (ROOT / 'lean-toolchain').read_text(encoding='ascii').strip()
        env['LEAN_PATH'] = os.pathsep.join(map(str, [out] + (deps if name in full else [])))
        path = out / (name + '.olean')
        cmd = [args.lean, '-j1', '-DElab.async=false', '-s', '65536', '-o', str(path), name + '.lean']
        test = subprocess.run(cmd, cwd=out if name in extra else ROOT, env=env, capture_output=True, **FLAGS)
        log = (test.stdout + test.stderr).decode('utf-8', 'replace')
        logfile = out / (name + '.txt')
        logfile.write_text(log, encoding='utf-8', newline='\n')
        if test.returncode or not path.is_file() or re.search(r'\b(?:warning|error):', log):
            raise RuntimeError(f'{logfile}\n{log[:3000]}')
        statements = REPORT.findall(log)
        expected = len(re.findall(r'^#print axioms\s+', src[name], flags=re.M))
        if len(statements) != expected or not statements:
            raise RuntimeError(f'{name} has {len(statements)} axiom reports, expected {expected} positive.')
        for theorem, report in statements:
            axioms = {a.strip() for a in report.split(',') if a.strip()}
            if axioms - BASE:
                raise RuntimeError((theorem, sorted(axioms - BASE)))
            tally.update(axioms)
        total += len(statements)
        print(f'{i:2d}/{len(order)} {name} ({len(statements)} reports)', flush=True)
    print('Axiom reports', total, dict(tally))
    print('Elapsed seconds', round(time.monotonic()-start, 2))


if __name__ == '__main__':
    main()
