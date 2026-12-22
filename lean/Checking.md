# Checking the proofs

The [statement index](../Proofs.md) links the [papers](../Zhou-papers.pdf) to the relevant declarations. The ordinary build checks the general arguments and the small numerical cases. The larger computations for the first paper have a separate driver.

## Lean 4.29.1

Use the directory containing this file as the working directory. The scripts need Python 3.10 or later. The executable selected by `lean` must have the version in [lean-toolchain](lean-toolchain). Use `--lean PATH` with an absolute path to select it explicitly.

The standard library suffices for the following checks.

```sh
python check.py --std
python check.py --only MixedMoments
```

The second command checks both power-sum tests with a bound on the number of candidate exponents as input. The proof of that bound in [CandidateBound](CandidateBound.lean) uses Mathlib. To check all the files, use Mathlib at tag `v4.29.1`. With Lake and an Internet connection, run the following commands.

```sh
lake update
lake exe cache get
python check.py
```

An existing checkout at the same tag with its compiled dependencies also works. The driver checks the Lean version. It relies on the supplied checkout for the Mathlib revision.

```sh
python check.py --mathlib /path/to/mathlib
python check.py --only CandidateBound --mathlib /path/to/mathlib
python check.py --only FourStrategies FourFixedRanges --mathlib /path/to/mathlib
python check.py --only GaussianEntropy --mathlib /path/to/mathlib
```

[check.py](check.py) reads imports, sorts the modules and invokes Lean on one module at a time. It starts with a fresh directory under `.lake/checks`. To select another parent directory, use `--build PATH`. The full run ends with [ZhouPapers.lean](ZhouPapers.lean), which imports all the modules. A conventional `lake build` uses the same module roots.

The checker rejects warnings and errors. It matches the number of reports in each log to the source commands `#print axioms`. Reported dependencies must be contained in `propext`, `Classical.choice` and `Quot.sound`. These reports concern selected declarations, including repetitions across files. They do not count distinct mathematical results. Use `#check` after importing a module to see a theorem's type. For example, the axiom report for `EndpointProduct.quotient_of_niwa` describes a proof of an implication. Its type displays the extra hypothesis. For interactive use with Lake, build the library with `lake build`. The checker writes its objects to a separate directory.

## Optional proof of the wider quotient in Paper 1

[EndpointProduct.lean](EndpointProduct.lean) proves the elementary formula for selected exponents $A\le d<2A$ with $A\ge3$. For prime exponents $A\le d<4A$ with $A\ge4$, the ordinary build checks the implication from Niwa's theorem. In both cases the endpoint $B$ may exceed the selected exponents. A separate check supplies that theorem from the author's Lean proof.

Save the following pinned file outside the directory containing the paper modules.

<https://raw.githubusercontent.com/k8-glitch/mersenne-rigidity/c3a473ca809a99f2562e134c04d0b7efa60737d1/MersenneRigidity.lean>

With the same Mathlib installation as above, use the following command.

```sh
python check.py --only EndpointProduct --niwa /path/to/MersenneRigidity.lean
```

For an existing checkout add `--mathlib /path/to/mathlib`. The checker reads the local source, normalizes CRLF to LF and checks its SHA-256 against `4ec04f6d0d43337e2ac96e7543045c381d2b2c9b8068e24bf7d699b0042361a2`. It compiles the proof with Lean 4.29.1. The author's script specifies 4.25.2.

The generated `NiwaLinked.lean` in the reported build directory proves `EndpointProduct.niwa` from `MersenneRigidity.mersenne_rigidity`. This discharges the extra hypothesis in `exact_product_of_niwa` and `quotient_of_niwa`. The resulting theorems `EndpointProduct.wider` and `EndpointProduct.wider_quotient` give the multiplicative identity and the exact quotient, respectively. The reports are in `MersenneRigidity.txt` and `NiwaLinked.txt`.

## Interval computations for the first paper

The input file [divisors.csv](../source/products/divisors.csv) lists proposed proper divisors. Each row contains a prime exponent and a divisor of its Mersenne number. The driver checks the bounds and the congruence for each row. The [Lean rejection test](Segments.lean) discards an index only on proof of a proper divisor of the exponent or of the Mersenne number. Otherwise a separate test is required.

Choose one of the following commands in order of increasing cost. Each command includes the first range. Choose a build directory outside the Lean sources, with space for the generated sources, compiled objects and logs. The optional Python package `gmpy2` accelerates generation. The Lean checks run independently of that library. Start with one worker.

```sh
python intervals.py ../interval-build --through 65536 --jobs 1
python intervals.py ../interval-build --through 216092 --reduce --jobs 1
python intervals.py ../interval-build --through 216092 --jobs 1
```

The upper endpoint is **exclusive**. On success the final declarations in namespace `Certificate` have the following meanings.

| Command | Declarations | Conclusion |
| --- | --- | --- |
| First | `first_four`, `exact65536` | The counts are 1, 3, 7, 15 and the list of 26 exponents in the range from 3 through 65,535 is complete. |
| Second | `reduction216092`, `remaining_order216092`, `remaining_size216092` | All 30 listed exponents give primes. Every other hit from 3 through 216,091 must occur in the explicit increasing list of 1,822 remaining exponents. |
| Third | `exact216092` | The list of 30 is complete through 216,091. This run checks every remaining Lucas–Lehmer recurrence in Lean. |

All three commands prove `endpoint_collision` as well. The calculation supplies the count of 15 used in [EndpointCollision.collision](EndpointCollision.lean). The resulting theorem gives the same three input residues at 256 and 65,536 and different gcd residues modulo four.

The second command also produces `finish216092`. It takes the absence of hits on the remaining list as a hypothesis. The third command proves the full list directly from the segment counts and positive tests. There are also two intermediate endpoints. In full mode, `through132050` counts hits in the range from 65,537 through 132,049 and `exact132050` gives membership from 3 through 132,049. In reduction mode the driver proves `exact65536` and writes the reduction for the requested upper endpoint alone. The endpoints 132,050, 163,794 and 216,092 leave 768, 1,166 and 1,822 tests respectively.

[intervals.py](intervals.py) writes proposed intermediate residues in hexadecimal. [Fold.checkpoint](Fold.lean) checks each intervening run of squarings by kernel reduction, starting at 4. [Steps.finish](Steps.lean) turns the last residue into the primality decision. The [interval proofs](Initial.lean) join adjacent segments, treating 65,536 separately. The [reduction](Screen.lean) keeps each untested case as an explicit alternative.

The generated statements are in `BUILD/certificates`. Look for `Through65536.lean`, `Exact65536.lean`, `Endpoint65536.lean` and, for the second command, `Reduction216092.lean`. The logs are next to the object files in the fresh `BUILD/kernel-*` directory.

Use `--generate-only` for the arithmetic and source generation alone. Use `--check-only` with the same directory and options to check previously generated test files. Each check creates fresh objects and regenerates the joins. Generation alone gives no kernel certificate. Long runs can take days, particularly for the last range. Keep the distributed [source directory](../source/products/main.tex) in place so the driver can find the divisor table.

### Independent checks for the first paper

Three smaller commands use the same table and driver. Each works independently of the full list.

~~~sh
python intervals.py ../restart-build --restart
python intervals.py ../three-build --triple --mathlib /path/to/mathlib
python intervals.py ../last-build --last
~~~

The first command proves `restart_count` and `restart_collision` in the namespace `Certificate`. It treats only the 360 exponents from 85,936 through 86,295. After the divisor tests, only 86,239 and 86,243 need Lucas–Lehmer checks. The result gives two endpoints with opposite parities whose three residues agree with those at the upper end of the fifth interval.

The second command checks just 86,243, 110,503 and 132,049 in Lean. It proves `interval_modulus` for the fifth interval without any hypothesis about the remaining exponents. It needs Mathlib at the tag above. For the local Lake checkout omit `--mathlib`. With a regular `--through` endpoint of 132,050 or higher, supplying `--mathlib` adds the proof of the same statement after the usual run.

The third command verifies the independent interval from 163,794 through 216,091. After the divisor checks, 657 exponents in this interval require Lucas–Lehmer tests. `Certificate.last` states that the only exponent giving a prime value is 216,091. The third command is much more expensive than the first two.

## Separate arithmetic checks

From the top directory the following commands reproduce the divisor checks, the endpoint example and the power-sum examples.

```sh
python source/products/recheck.py
python source/products/recheck.py --listed
python source/products/recheck.py --full
python source/products/collision.py
python source/powers/verify.py
python source/choices/verify.py
```

The default [recheck.py](../source/products/recheck.py) checks all 16,822 proper divisors, the table sizes and a short set of 54 recurrences. The option `--listed` checks 72 recurrences, including every listed positive. The option `--full` recomputes all 2,469 remaining recurrences, including 53 below 257. For a subinterval use `--range START END` with an exclusive endpoint. These computations use ordinary exact integer arithmetic.

The other files named `verify.py` can each be run with Python from their paper's source directory. They document the particular finite checks they perform. Run without Python's optimization flags so assertions remain active.

### The 96-bit test in Paper 2

[bound.cpp](../source/powers/bound.cpp) recomputes the bound on the number of ones used in the 96-bit test. It reads no factor table. With a C++17 compiler and 64-bit `unsigned long long`, run the following commands in the directory containing the source.

```sh
c++ -std=c++17 -O3 bound.cpp -o bound
./bound 65536 131072
./bound
```

The second command checks a short interval and prints `65536 131072 5709 2304`. The first two fields are the inclusive lower endpoint and exclusive upper endpoint. The other fields count prime exponents and distinct exponents for which the program found a proper divisor. The last command covers the whole interval. Its expected output is `65536 4294967296 203273679 54707975`. This can take many hours on one core. For separate runs, use disjoint adjacent intervals and sum the last two columns. The five ranges in the article give intermediate totals.

The program uses ordinary modular arithmetic on compilers without a double-width integer type. To select this version explicitly add `-DPORTABLE`. For MSVC use `cl /O2 /std:c++17 bound.cpp` and run `bound.exe`. Where available, the default version uses `unsigned __int128` for a product of two 64-bit integers and Montgomery reduction. Both versions compare the residue of the power with the residue representing one.

The calculation supplies the bound $Z_4\leq148\,565\,704$. It leaves the residue $Z_4\bmod36$ and the five power sums as inputs to the test.

## Typesetting

The English manuscripts use XeLaTeX. From an individual source directory such as `source/orders`, run `latexmk -xelatex -interaction=nonstopmode -halt-on-error main.tex`. Keep the shared [preamble](../source/common.tex) in the parent directory. The files named `companions.tex` contain the statement numbers and destinations used for citations to the other papers.

For the collection, place each compiled `main.pdf` in `pdf` under its directory name, including `guide.pdf`. Run `python source/collect.py` from the top directory with PyMuPDF installed. The [assembler](../source/collect.py) preserves local page numbers and turns links between papers into internal destinations. The supplied reference numbers correspond to the distributed TeX sources.
