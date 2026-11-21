# Ten-point Lean translation

The source is [the hand proof](hand/ASSEMBLY.md). The Lean translation
uses the same repository layout as the nine-point library. Common geometry,
area-preserving normalization and the polynomial certificate checker are under
[`Heilbronn/Common`](../Heilbronn/Common). Ten-point constructions, families
and case theorems are under [`Heilbronn/Ten`](../Heilbronn/Ten).

The unrestricted ten-point theorem is still conditional in Lean.
[`Uniqueness.lean`](../Heilbronn/Ten/Uniqueness.lean) assembles the proof
with hypotheses for the remaining one-corner and six-contact counts.
The attainment theorem and the lower bound on
`heilbronnNumber 10` are unconditional.

## Remaining occupancy cases

The names and transposition conventions follow the hand proof.

- **One corner (9)** — IITTT, IIRTT, BITTT, BIRTT, BIITT, BIIRL, BIIRT, BBIIT, BBIIR.
- **Six boundary contacts (13)** — ITTT, IRTT, IITT, IIRL, IIRT, BTTT, BRTT, BITT, BIRL, BIRT, BIRR, BIIT, BIIR.

The remaining seven-contact exclusion reduces to six-contact BIIR. Within BIIR,
the open crossings are AB/EF, BC/EF, BC/FH, CS/FH, and SE/HA.

## Checked results

| Hand-proof step | Lean translation |
| --- | --- |
| [Attainment](hand/ATTAINMENT.md) | [Construction](../Heilbronn/Ten/Construction.lean) proves the cubic root isolation, its candidate area, exact attainment, and the active-triangle list. |
| [Normalization](hand/NORMALIZATION.md) | [GlobalStructure](../Heilbronn/Ten/Normalization/GlobalStructure.lean) and [ContactCatalogue](../Heilbronn/Ten/Normalization/ContactCatalogue.lean) reduce a maximizer to the canonical corner and boundary-contact families. |
| [Local rigidity](hand/LOCAL_RIGIDITY.md) and reversal | [LocalRigidity](../Heilbronn/Ten/LocalRigidity.lean) proves strict local optimality in the full configuration space. [NormalizationReversal](../Heilbronn/Common/NormalizationReversal.lean) transfers equality backward through the finite sequence. |
| [Three and four corners](hand/THREE_CORNERS_COMPLETE.md) | [FourCorners](../Heilbronn/Ten/Corners/FourCorners.lean) excludes four occupied corners. The [three-corner assembly](../Heilbronn/Ten/Corners/TypeIII.lean) excludes all three-corner placements, including every split of the lower fan. |
| [One corner](hand/C1_EXTERIOR_REDUCTION.md) | The [placement catalogue](../Heilbronn/Ten/OneCorner/Catalogue.lean) gives the exact pentagon and 32 exterior rows. [Pentagon](../Heilbronn/Ten/OneCorner/Pentagon.lean) excludes the exact pentagon by checking all 42 leaves, including 34 fixed polynomial sums. [Completion](../Heilbronn/Ten/OneCorner/Completion.lean) also excludes 23 exterior rows, including every placement with three lower points, the three-cap placements with two central points or with one lower and one central point, both placements with a side pair and a top point, and the placement with two lower points and one each in the central, side, and top regions. |
| [Adjacent corners](hand/TYPE_II_COMPLETE.md) | The [shear normalization](../Heilbronn/Ten/Corners/AdjacentCorners/Normalization.lean) puts the bottom anchor in the left half or gives a third occupied corner. [TwoTwoThree](../Heilbronn/Ten/Corners/AdjacentCorners/TwoTwoThree.lean), [TwoThreeTwo](../Heilbronn/Ten/Corners/AdjacentCorners/TwoThreeTwo.lean), and [OneTwoFour](../Heilbronn/Ten/Corners/AdjacentCorners/OneTwoFour.lean) exclude three of the four count rows. [OneThreeThree](../Heilbronn/Ten/Corners/AdjacentCorners/OneThreeThree/Completion.lean) excludes the fourth, including 52 triangular-right and 258 nontriangular leaves. The [adjacent-corner theorem](../Heilbronn/Ten/Corners/AdjacentCorners/Completion.lean) is unconditional. |
| [Opposite corners](hand/OPPOSITE_CORNERS.md) | [OppositeCorners](../Heilbronn/Ten/Corners/OppositeCorners.lean) proves the two-per-half diagonal split and the central-mate lemmas. [OppositeCornerComplete](../Heilbronn/Ten/Corners/OppositeCornerComplete.lean) excludes the central and all three mixed combinations. |
| [Three points in a quadrilateral](hand/QUADRILATERAL_THREE.md) | [QuadrilateralThree](../Heilbronn/Ten/Hulls/QuadrilateralThree.lean) proves the affine capacity bound from four sector patterns and nine checked polynomial sums. [SquareQuadrilateralThree](../Heilbronn/Ten/Hulls/SquareQuadrilateralThree.lean) proves the sharper bound when the quadrilateral lies in the unit square. |
| [Six contacts](hand/N6_PLACEMENTS.md) | [SixBoundary](../Heilbronn/Ten/SixBoundary.lean) proves the placement catalogue, both anchor-region capacities, and that at least one free point lies in the anchor hexagon. [Completion](../Heilbronn/Ten/SixBoundary/Completion.lean) reduces the catalogue to thirteen count tuples up to transposition. Its dependencies include all two-lower placements, the [exact hexagon](../Heilbronn/Ten/SixBoundary/ExactHull.lean), the [one-upper, side-pair and top case](../Heilbronn/Ten/SixBoundary/UpperSidePairTop.lean), and the [two-upper and side-pair case](../Heilbronn/Ten/SixBoundary/UpperPairSidePair.lean). |
| [Seven contacts](hand/N7_CENTRAL_COMPLETION_PARENT.md) | [SingleExterior](../Heilbronn/Ten/SevenBoundary/SingleExterior.lean) excludes the sole exterior point in every arc class. [ThreeFive](../Heilbronn/Ten/SevenBoundary/SingleExterior/ThreeFive.lean) checks the remaining seven short arcs in both height orders, with 164 polynomial rows and four direct sign contradictions. [HeptagonTwoUpper](../Heilbronn/Ten/SevenBoundary/HeptagonTwoUpper.lean) reduces the two remaining all-interior counts to six-contact counts by moving the lower right contact inward while retaining clearance at least `93/2000`. |
| [Eight contacts](hand/N8_COMPLETE.md) | The [eight-contact modules](../Heilbronn/Ten/EightBoundary) check the canonical labeling, boundary ranges, line-arc reduction, triangle caps, all 34 polynomial sums, all three long-arc cases, and the [unconditional sharp bound and equality theorem](../Heilbronn/Ten/EightBoundary/Completion.lean). |

The proof in the sharp sign chamber handles a zero coordinate displacement
by specializing the surviving oblique inequality. For a positive remaining
displacement `z`, the resulting bound is
`s ≤ z(1-z)/(2(1+3z)) ≤ 1/18` on the doubled clearance. The manuscript
handles these faces by a limiting argument.

For the six-contact `(1,2,1,0,0)` count, [ArcCuts](../Heilbronn/Ten/SixBoundary/LowerUpperPairSide/ArcCuts.lean)
checks the short-arc exclusions and reduces the upper-pair line to eleven
crossings. The [AB/FH proof](../Heilbronn/Ten/SixBoundary/LowerUpperPairSide/AreaTables/ABFH/Branches.lean)
checks all fifteen terminal chambers, including two weighted polynomial sums.
The [EF/HA proof](../Heilbronn/Ten/SixBoundary/LowerUpperPairSide/AreaTables/EFHA/Branches.lean)
checks all 24 terminal chambers, including four weighted polynomial sums.
The [AB/SE proof](../Heilbronn/Ten/SixBoundary/LowerUpperPairSide/AreaTables/ABSE/Branches.lean)
checks all 43 terminal chambers.
The [CS/HA proof](../Heilbronn/Ten/SixBoundary/LowerUpperPairSide/AreaTables/CSHA/Branches.lean)
checks all 42 terminal chambers, including eight coordinate contradictions.
The [CS/EF proof](../Heilbronn/Ten/SixBoundary/LowerUpperPairSide/AreaTables/CSEF/Branches.lean)
checks all 36 terminal chambers, including nine weighted polynomial sums.
The [SE/FH proof](../Heilbronn/Ten/SixBoundary/LowerUpperPairSide/AreaTables/SEFH/Branches.lean)
checks all 51 terminal chambers.
The [crossing reduction](../Heilbronn/Ten/SixBoundary/LowerUpperPairSide/CrossingCompletion.lean)
leaves five crossings for this count.

For the six-contact `(1,0,1,2,0)` count, [Containers](../Heilbronn/Ten/SixBoundary/LowerRightTopPair/Containers.lean)
establishes the triangular and convex top-pair alternatives. [CoarseBox](../Heilbronn/Ten/SixBoundary/LowerRightTopPair/CoarseBox.lean)
proves both initial box versions. The triangular branch excludes the first lower ear in
[EarAC](../Heilbronn/Ten/SixBoundary/LowerRightTopPair/Tables/Triangular/EarAC.lean).
The convex branch proves `BPQ < 0` in [RootSign](../Heilbronn/Ten/SixBoundary/LowerRightTopPair/Tables/Convex/RootSign.lean).

The current source includes partial translations for IIRL, BIRL, BIRR, BRTT,
BIIR, and BIIRL, and for the top-pair and top-triple one-corner cases. The
shared [monotone-chain inequalities](../Heilbronn/Ten/Hulls/MonotoneChainSix.lean)
and [nested top-pair geometry](../Heilbronn/Ten/OneCorner/RightTopPair/Geometry.lean)
check. The top-pair coordinate bounds and the unfinished case tables still
need verification.

## Build

Run `lake build` from the repository root to check the nine-point library and
the exported ten-point results. To check just the ten-point assembly and its
dependencies, run `lake build +Heilbronn.Ten.Uniqueness`. Individual case modules
can be checked with `lake build +<module>`.
The eight-contact coefficient files are transcribed by
`python3 scripts/port_n10_eight_tables.py`. The exact pentagon tables and
case ledger are transcribed by `python3 scripts/port_n10_pentagon_tables.py`.
The scripts `port_n10_short_arc_tables.py`, `port_n10_top_three_five.py`,
`port_n10_long_caps.py`, `port_n10_corner_line.py`,
`port_n10_projected_signs.py`, `port_n10_triangle_ceilings.py`, and
`port_n10_cdgh_line.py` transcribe the first seven-contact arc tables and bounds.
`port_n10_side_line.py` transcribes BC/FG, or AH/DE with `--vertical`.
`port_n10_three_five.py` transcribes the remaining three-vertex arc rows.
Lean verifies the Grassmann–Plücker deductions used to derive additional
triangle signs. It checks each polynomial sum and each negative upper
bound by kernel reduction, using `Cert.check_sound` from the nine-point proof.
