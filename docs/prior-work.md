# Prior work

[Back to the README](../README.md)

Comellas and Yebra found a configuration of nine points whose smallest
triangle has area `A = (9√65 − 55)/320 ≈ 0.054876`. This gives `H₉ ≥ A`.
Optimality means that every placement of nine points in the square has a
triangle of area at most `A`. Uniqueness means that every placement attaining
`A` is the same up to a symmetry of the square and relabelling.

## The configuration and numerical bounds

- **Comellas and Yebra (2002).** F. Comellas and J. L. A. Yebra,
  [*New lower bounds for Heilbronn numbers*](https://doi.org/10.37236/1623),
  Electron. J. Combin. 9 (2002), R6. Simulated annealing followed by an analytic
  refinement to a local maximum gave new lower bounds for `n = 7, …, 10` and
  `n = 12` (the value `1/27` for `n = 11` is Goldberg's, 1972), among them the
  nine points of `Nine.optimalConfiguration`, with least area `A`.
- **Chen, Xu and Zeng (2017).** L. Chen, Y. Xu and Z. Zeng,
  [*Searching approximate global optimal Heilbronn configurations of nine points in the unit square via GPGPU computing*](https://doi.org/10.1007/s10898-016-0453-1),
  J. Global Optim. 68 (2017), 147–167. Their GPU branch-and-bound search
  localized maximizers up to square symmetries and reported the upper bound
  `H₉ < 0.054878314`.
- **Monji, Modir and Kocuk (2025).** A. Monji, A. Modir and B. Kocuk,
  [*Solving the Heilbronn triangle problem using global optimization methods*](https://arxiv.org/abs/2512.14505),
  arXiv:2512.14505. The authors report a numerical optimum of `0.0548767`
  within Gurobi's solver tolerances.
- **Sudermann-Merx (2026).** N. Sudermann-Merx,
  [*From Global Optimization to Exact Coordinates: Heilbronn's Triangle Problem on the Unit Square Using Mixed-Integer Nonlinear Optimization*](https://arxiv.org/abs/2603.11107v3),
  arXiv:2603.11107, version 3 (27 October 2026). Mixed-integer nonlinear
  optimization solves `n = 9` within the solver's floating-point tolerances in
  about eight minutes, and `n = 10` in under seven hours. Exact evaluation
  of the reconstructed configurations for `n ≤ 10` gives lower bounds.
  Section 2.2 gives the boundary structure used in the normalization of
  a nine-point maximizer.

## Exact optimality and uniqueness

Tyler Satchel Orden and Ethan Hendren give independent computer-assisted
proofs of the value and uniqueness. Their original Zenodo deposits predate
the Lean formalization. [Tej Stead's record for the square](https://math.tejstead.com/heilbronn/square/9/)
and [MathWorld](https://mathworld.wolfram.com/HeilbronnTriangleProblem.html)
discuss the proofs.

- **Tyler Satchel Orden.** The [certificates and code, 10 November 2026](https://doi.org/10.5281/zenodo.24094373)
  accompany [*An exact solution of Heilbronn's triangle problem for nine points in the unit square*](https://aixiv.online/abs/2611.02313).
  Orden reduces the search to explicit domains and checks the leaves of a
  branch-and-bound tree with integer arithmetic. A strict local inequality
  over `ℚ(√65)` rules out other maximizers near the construction.
  The [Zenodo archive](https://doi.org/10.5281/zenodo.25157351)
  includes the full set of leaf certificates and instructions for checking them.
- **Ethan Hendren.** [*A computer-assisted proof that the known nine-point Heilbronn configuration in the unit square is optimal*](https://doi.org/10.5281/zenodo.24703811)
  states the value and equality case in Theorem 1.1. The [original deposit](https://doi.org/10.5281/zenodo.24234317)
  is dated 14 November 2026. Hendren subdivides boxes of point coordinates.
  A linear programming solver proposes dual multipliers, which the program
  checks in exact arithmetic. A local certificate handles boxes near the
  optimum. Section 8 explains why a full check requires rerunning the
  [search code](https://github.com/NERD-NEH007/heilbronn-discovery-lab/tree/v1.0-n9).
  The separate rational check covers a sample of the nine-point exclusions.

## The Lean proof

The [Palomar entry of 20 November 2026](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-20-000006&version=1)
records The-Anh Vu-Le's [Lean formalization](../Heilbronn/Nine/Uniqueness.lean).
The theorem `Nine.optimal_value` proves that the maximum is attained at `A`,
and `Nine.heilbronn_number` gives `H₉ = A`. The theorem
`Nine.optimal_configurations` identifies all maximizers up to symmetry and
relabelling.

The proof classifies maximizers by the corners and sides they touch. Sharp
area inequalities force the Comellas–Yebra configuration in the equality
case. Strict local optimality transfers uniqueness back through the
area-preserving shears used in the normalization. Lean's kernel checks the
geometric arguments and the fixed rational polynomial certificates. The
formalization does not import certificates from Orden or Hendren.

For nine points in convex position, Zeng, Lu, Dehbi, Chen and Wang
([2020](https://doi.org/10.1007/978-3-030-41258-6_23)) give a computer-assisted
inequality for convex nonagons. The Lean proof handles this case directly.

## Other cases

### Five to eight points in the unit square

Yang, Zhang and Zeng proved [`H₅ = √3/9`](https://math.tejstead.com/heilbronn/square/5/).
Tej Stead credits [`H₆ = 1/8`](https://math.tejstead.com/heilbronn/square/6/)
to Yang and Zhang (1980). A proof appears as Theorem 3 of Yang, Zhang and
Zeng, Chinese Ann. Math. Ser. A 13 (1992), 503–515. The computer-assisted
proofs for `n = 7` and `n = 8` are due to
[Zeng and Chen (2011)](https://doi.org/10.1007/978-3-642-21046-4_11) and
[Dehbi and Zeng (2022)](https://doi.org/10.1007/s11424-022-1220-7), respectively.

### Ten points in the unit square

The Comellas–Yebra configuration attains `0.04653741958254177…`, the unique
real root of `3456x³ − 1764x² + 268x − 9`.
[Muaz Atiq](https://doi.org/10.5281/zenodo.22674658) reports heuristic
searches for `n = 10, 11, 12`. [Sudermann-Merx](https://arxiv.org/abs/2603.11107v3)
reports numerical optimality for `n = 10` within solver tolerances.

- Christos Panorias gives a matching upper bound in
  [Theorem 1.1](https://doi.org/10.5281/zenodo.24186293)
  ([original deposit, 6 November 2026](https://doi.org/10.5281/zenodo.23996499)).
  His computer-assisted proof uses affine normalization and exact rational
  subdivisions. Section 8 leaves the classification of maximizers open.
- [The-Anh Vu-Le's draft of 15 November 2026](https://github.com/vltanh/lean4-heilbronn/pull/2)
  gives a [hand proof](https://github.com/vltanh/lean4-heilbronn/blob/60695bb8660a983bcf0acc7d90457b7b1569b23d/n10/hand/ASSEMBLY.md)
  and a [computer-assisted proof](https://github.com/vltanh/lean4-heilbronn/blob/60695bb8660a983bcf0acc7d90457b7b1569b23d/n10/PROOF.md)
  of the value and uniqueness up to square symmetries and relabelling.
  The [Lean formalization at `60695bb`](https://github.com/vltanh/lean4-heilbronn/blob/60695bb8660a983bcf0acc7d90457b7b1569b23d/n10/LEAN.md)
  proves attainment. The upper bound and uniqueness depend on hypotheses
  excluding certain cases with one occupied corner or six boundary contacts.
- Zhekai Shen studies the stability of the optimum. His
  [supplementary proofs](https://doi.org/10.5281/zenodo.24471446) describe a
  motion along which the critical triangles have equal area. His
  [global search](https://doi.org/10.5281/zenodo.24464829) uses Vu-Le's
  code to bound the distance from a normalized near-maximizer to the
  Comellas–Yebra configuration.

### Eleven to thirteen points in the unit square

In [Theorem 1](https://zenodo.org/records/25134829/files/polygons.pdf),
Rhys Chappell gives computer-assisted proofs of optimality and uniqueness
up to square symmetries and relabelling. The
[Zenodo deposit of 12 December 2026](https://doi.org/10.5281/zenodo.25134829)
includes the certificates and verification code. Chappell reports that
independent review is pending.

| `n` | Reported optimum | Configuration |
| --- | --- | --- |
| 11 | `1/27` | [Michael Goldberg (1972)](https://math.tejstead.com/heilbronn/square/11/) |
| 12 | `0.032598858691819698…` | [Comellas and Yebra](https://math.tejstead.com/heilbronn/square/12/) |
| 13 | `0.027019916669111361…` | [Peter Karpov, refined by Tej Stead](https://math.tejstead.com/heilbronn/square/13/) |

For `n = 11`, [Scott Schubr](https://doi.org/10.5281/zenodo.24801510)
proves optimality and uniqueness among configurations invariant under
reflection in a line parallel to a side. [Tomás Correia](https://doi.org/10.5281/zenodo.24895662)
proves the unrestricted value using Panorias's subdivisions and Shen's
local isolation result. His Lean theorem `heilbronn_eleven_conditional`
assumes the affine reduction, the bounds for `n = 7, 8`, local isolation
and the remaining box exclusions.

For `n = 12`, the value is the positive root of `64x³ + 80x² + 28x − 1`.
For `n = 13`, Chappell specifies the exact coordinates by quadratic equations
and isolating boxes in Sections 1.4–1.5.

### Lower bounds in the unit square for `n ≥ 14`

The configurations in [Stead's square records](https://math.tejstead.com/heilbronn/square/)
give lower bounds on `Hₙ`. The decimal bounds below are rounded down.

| `n` | Lower bound | Construction |
| --- | --- | --- |
| 14 | `0.0243039796209924` | [Mark Beyleveld](https://math.tejstead.com/heilbronn/square/14/), exact coordinates by [Chappell](https://github.com/rhyschappell/heilbronn-n14-exact) |
| 15 | `0.0212105410054906` | [Nathan Sudermann-Merx](https://math.tejstead.com/heilbronn/square/15/) |
| 16 | `7/341` | [Mark Beyleveld](https://math.tejstead.com/heilbronn/square/16/) |
| 17 | `0.0172616770725236` | [Chouaieb Nemri](https://math.tejstead.com/heilbronn/square/17/) |
| 18 | `0.0155260599407024` | [Shengtong Zhang](https://math.tejstead.com/heilbronn/square/18/) |
| 19 | `0.0139478620814845` | [Tej Stead, refined by Rob Gardiner](https://math.tejstead.com/heilbronn/square/19/) |

For `n = 14`, the exact minimum area of Beyleveld's configuration is the
least positive root of `320x³ + 768x² − 60x + 1`.
[Sudermann-Merx and Stead](https://arxiv.org/abs/2611.38364) describe a
heuristic search with rational verification of lower bounds.
[Ethan Hendren](https://doi.org/10.5281/zenodo.24703702) studies
`20 ≤ n ≤ 100`. Except at `n = 97`, he gives certificates for local maxima
near the reported configurations. These leave global optimality open.

### Other regions and related work

[Chappell](https://doi.org/10.5281/zenodo.25134829) treats the triangle
for `11 ≤ n ≤ 13`, the disk for `11 ≤ n ≤ 14` and the problem normalized
by the points' own convex hull area for `12 ≤ n ≤ 15`.
[Sudermann-Merx](https://arxiv.org/abs/2607.15021) certifies a relative
optimality gap of at most `10⁻⁴` in the unit right triangle for `n ≤ 8`.
[Georgiev, Gómez-Serrano, Tao and Wagner](https://arxiv.org/abs/2511.02864)
report AlphaEvolve constructions in triangles and convex regions.
[Dawid Trela](https://arxiv.org/abs/2609.25035) studies the forces exerted
by minimum-area triangles at an optimum.

## Formalizations

Tej Stead's [`heilbronn-convex-3-8`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-02-000012&version=1)
(Lean 4, registered on Palomar on 2 September 2026) proves the Heilbronn
numbers and optimal configurations for `n = 3, …, 8` of a different problem,
points normalized by the area of their own convex hull, with no fixed
container. [Hendren's HeilbronnLean](https://doi.org/10.5281/zenodo.24986725)
gives a lower bound for nine points with that same normalization. For
`H₉` the container is the fixed unit square.

OpenAI's Lean proof of a lower bound `n^(−2+η)` in the unit square
([openai/math](https://github.com/openai/math/blob/main/lean/docs/191.md),
October 2026) and the statements of Erdős Problem 507 and Green's Problem 77 in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/507.lean)
concern the asymptotics.
