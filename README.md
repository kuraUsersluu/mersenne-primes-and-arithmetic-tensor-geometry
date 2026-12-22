# Mersenne primes, residue tests and arithmetic tensor geometry

[Reading guide](pdf/guide.pdf) · [All 23 papers in one PDF](Zhou-papers.pdf) · [Index of formal proofs](Proofs.md) · [Checking the Lean files](lean/Checking.md) · [Related open questions](RELATED_PROBLEMS.md)

The collection studies counts of Mersenne primes, tests for candidate divisors, and related questions in tensor geometry and combinatorics. The [reading guide](pdf/guide.pdf) distinguishes the count of prime values from the count of exponents with a divisor in a specified range.

## Provenance and human involvement

The mathematical prose, proposed arguments, TeX sources, Lean files, and repository organization in this collection were generated in this project by ChatGPT 6.3 Astra. Human participation was limited to selecting broad directions, requesting revisions for readability, and arranging parts of the papers and the collection. The human participant does not claim authorship of the mathematical contributions, has not independently read or verified the mathematical content of the individual papers, and does not claim priority for any result in this repository.

This paragraph records the stated provenance of the repository. It does not determine copyright ownership, authorship under any jurisdiction, or the legal status of material generated with AI assistance. Copyright protects expression and does not by itself cover mathematical facts, ideas, methods, or discoveries. The repository grants rights only to the extent that its rights holders are entitled to grant them.

The manuscripts are research drafts. They have not been presented here as peer-reviewed or accepted publications. The repository does not seek priority for any contribution.

## Citation, source attribution, and priority concerns

Please cite the relevant paper, link to this repository or its versioned release, and state any changes when you use or extend the collection. Authors who cite or extend the collection are invited to publish the corresponding proof scripts, source code, data, and reproducible certificates whenever they hold the relevant rights. This is a voluntary scholarly invitation intended to keep each extension inspectable and reusable.

If a statement appears to reproduce, strengthen, or depend on a result that is not cited, please open a GitHub issue. Include the paper or file, the statement, the source paper, and the relevant page, theorem, or URL. A citation issue is a request for correction and attribution. It does not make a priority claim on behalf of this repository.
A ready-made form is available in the [citation and priority issue template](.github/ISSUE_TEMPLATE/citation-or-priority-concern.md).

The detailed comparison in [RELATED_PROBLEMS.md](RELATED_PROBLEMS.md) records the open questions that have been checked so far. It separates direct answers from conditional results, special cases, extensions, and consequences derived during the comparison.

## Lean and computational verification

The repository contains 359 Lean source files. They target Lean 4.29.1 and Mathlib v4.29.1. [Proofs.md](Proofs.md) links selected statements to Lean declarations and records the inputs assumed by those declarations.

Recorded checks for selected declarations and generated certificates report only <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code> in their <code>#print axioms</code> output. A source scan found no <code>sorry</code>, <code>admit</code>, <code>unsafe</code>, <code>native_decide</code>, or new <code>axiom</code> declarations in the distributed Lean files.

These statements describe the recorded checks. They do not assert that the complete collection was checked in one clean build or that every analytic estimate and external theorem used in the manuscripts has been formalized. Paper 1 uses a separate driver for its larger arithmetic computations. The generated certificates cover the ranges stated in the checking notes and leave explicit conditional cases. The first four historical counts of Mersenne-prime exponents are checked in the stated ranges. The fifth count remains undetermined, and the collection does not prove Zhou's conjecture.

The commands, versions, hypotheses, and limitations are documented in [lean/Checking.md](lean/Checking.md).

## License and the No Claude reservation

This repository uses the [MIT + NO CLAUDE License, version 1.0](LICENSE). The license grants MIT-style permissions to ordinary users, including use, modification, redistribution, sublicensing, and commercial use. It reserves rights against Anthropic, PBC, its affiliates, people acting on their behalf, and Anthropic-operated crawlers, training or evaluation pipelines, models, products, and services when they operate for Anthropic's benefit.

The reservation covers access, copying, crawling, scraping, indexing, ingestion, training, post-training, fine-tuning, reinforcement, distillation, evaluation, benchmarking, synthetic-data generation, modification, distribution, and other uses described in the license. It must be preserved in substantial copies and derivative works covered by MITNC-1.0.

Independent users may choose their own tools for their own non-Anthropic purposes. The license does not by itself ban an independent user from using Claude, and an ordinary citation does not by itself impose the license on unrelated work. The reservation applies only to rights the repository is entitled to grant. It does not restrict uses allowed by law or imply ownership of mathematical facts, ideas, or methods.

MITNC-1.0 is a custom source-available license. Its organization-specific reservation places it outside the OSI-approved Open Source category under [OSD §5](https://opensource.org/osd). The license text follows the [MITNC-1.0 reference license](https://github.com/the-shop/mitnc/blob/c60939f0d38bcd3368c16680de33d2cf96adb87a/LICENSE), with this repository's [LICENSE](LICENSE) controlling the materials here.

## Third-party material

Public references, cited theorems, Mathlib, and any external Lean material retain their own licenses and notices. This repository does not relicense material that it is not entitled to relicense.

## Related questions addressed by the collection

The collection contains results that answer or advance questions raised in other papers. The detailed statements and boundaries are in [RELATED_PROBLEMS.md](RELATED_PROBLEMS.md).

| Area | Status in this collection |
| --- | --- |
| Binary reverse multiplication-friendly embeddings | The minimum degree for seven binary products is 16. The rate $1/2$ is impossible over $\mathbb F_2$ from six products onward. |
| Products of bounded-height rationals | The optimal leading constant $4\log 2$ is obtained for product-set loss. |
| Approximate inclusion-exclusion | For fixed $d>2$, the maximal excess has order $\Theta_d(n^{(d-1)/2}2^{-n})$ under the stated intersection conditions. |
| Fixed-color Mastermind and binary coin weighing | The leading term $(2+o(1))n/\log_r n$ follows for fixed $r\ge2$. The $n$-color, $n$-position case receives a $2n-o(n)$ lower bound. |
| Small products of function spaces | A geometric-integral equality classification and a mixed-space extension of the small-square theory are given in the stated ranges. |
| Prime orders and Mersenne divisors | The unconditional upper bound improves the earlier $\log\log\log x$ factor. The conjectured $x/(\log x)^2$ scale remains open. |
| Candidate-divisor models | The candidate weight law follows under the Hughes estimate. It does not prove the actual prime-factor Poisson model. |

## I. Exact counts and power sums

| No. | Paper | Source |
| ---: | --- | --- |
| 1 | [Lucas–Lehmer products and exact counts of Mersenne primes in intervals](pdf/products.pdf) | [TeX](source/products/) |
| 2 | [Recovering the multiplicity of one from power sums on a geometric progression](pdf/powers.pdf) | [TeX](source/powers/) |
| 3 | [Adaptive choices of four power sums on powers of two](pdf/choices.pdf) | [TeX](source/choices/) |

## II. Multiplicative orders and prime pairs

| No. | Paper | Source |
| ---: | --- | --- |
| 4 | [Small prime divisors of multiplicative orders and prime factors of Mersenne numbers](pdf/orders.pdf) | [TeX](source/orders/) |
| 5 | [Small prime factors of the multipliers in prime pairs of the form p, kp+1](pdf/candidates.pdf) | [TeX](source/candidates/) |
| 6 | [Power residues in prime pairs and weighted bounds for Mersenne divisors](pdf/residues.pdf) | [TeX](source/residues/) |
| 7 | [Simultaneous multiplicative cosets on short intervals and avoidance of the identity class](pdf/shifts.pdf) | [TeX](source/shifts/) |

## III. Tensor restrictions and valuations

| No. | Paper | Source |
| ---: | --- | --- |
| 8 | [Subrank of multiplication in products of fields](pdf/multiplication.pdf) | [TeX](source/multiplication/) |
| 9 | [Subrank in even degree and rational points on plane cubics](pdf/even.pdf) | [TeX](source/even/) |
| 10 | [Small products of two spaces of rational functions](pdf/series.pdf) | [TeX](source/series/) |
| 11 | [Fixed rational restrictions of group tensors and counts of Mersenne divisors](pdf/tensors.pdf) | [TeX](source/tensors/) |
| 12 | [Counting zeros from grids of nonzero residue classes](pdf/grids.pdf) | [TeX](source/grids/) |
| 13 | [Entropy of collinear tensors and the cost of detecting a split valuation](pdf/matching.pdf) | [TeX](source/matching/) |

## IV. Labels and compatible targets

| No. | Paper | Source |
| ---: | --- | --- |
| 14 | [Products of rational numbers of bounded height and the effect of deleting entries](pdf/heights.pdf) | [TeX](source/heights/) |
| 15 | [Diagonal perturbations of residue tables](pdf/diagonal.pdf) | [TeX](source/diagonal/) |
| 16 | [Collisions in residue tables with small integer or rational labels](pdf/collisions.pdf) | [TeX](source/collisions/) |
| 17 | [Simultaneous divisibility tests on short intervals of odd integers](pdf/compatible.pdf) | [TeX](source/compatible/) |

## V. Approximation and recovery

| No. | Paper | Source |
| ---: | --- | --- |
| 18 | [Polynomial approximation of sums of block indicators from aggregate queries](pdf/approximation.pdf) | [TeX](source/approximation/) |
| 19 | [Detecting zero classes from match counts for candidate Mersenne divisors](pdf/queries.pdf) | [TeX](source/queries/) |
| 20 | [Adaptive recovery from match counts with restricted queries](pdf/recovery.pdf) | [TeX](source/recovery/) |

## VI. Binary product spaces

| No. | Paper | Source |
| ---: | --- | --- |
| 21 | [The dimension of a product space over the binary field](pdf/square.pdf) | [TeX](source/square/) |
| 22 | [The binary threshold for seven products](pdf/seven.pdf) | [TeX](source/seven/) |
| 23 | [A coding bound for ordinary binary subrank](pdf/asymptotic.pdf) | [TeX](source/asymptotic/) |
