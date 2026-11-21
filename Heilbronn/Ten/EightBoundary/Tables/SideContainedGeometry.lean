module

public import Heilbronn.Ten.EightBoundary.SideContainedPlacement
public import Heilbronn.Ten.EightBoundary.Tables.SideContained
public import Heilbronn.Ten.EightBoundary.Tables.SideLineGeometry

/-!
# The four contained same-side 4/4 rows

The placement in ABEF, the orientation of both internal diagonals, and the
row signs of N8_SIDE_CONTAINED.md prove nonnegativity of the printed factors.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables.SideContained

open Heilbronn.Nine.RadialCatalogue
open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Cert Cert.Expr

section Rows

variable {a b c d e f g h : ℝ} {O P : Point}
local notation "V" => octagon a b c d e f g h
local notation "Q" => eightConfig a b c d e f g h O P
local notation "X" => literalCoordinates a b c d e f g h O P
local notation "z" => unitCoordinates X

private theorem strict_reverse {A B C : Point} (h : sarea A B C < 0) : 0 < sarea B A C := by
  rw [sarea_swap₁₂]
  exact neg_pos.mpr h

private theorem positiveOP (hline : lineWord V O P = LineClass.sideFour.word)
    (i : Fin 8) (hi : 4 ≤ i.val) : 0 < sarea (V i) O P := by
  rw [← sarea_cycle]
  exact sideFour_pos hline hi

private theorem negativeOP (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (i : Fin 8) (hi : i.val < 4) : sarea (V i) O P < 0 := by
  rw [← sarea_cycle]
  exact sideFour_neg hmin hline hi

private theorem spreadABEF (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea Q) (C : SideContainedPlacement a b c d e f g h O P) :
    0 ≤ (spreadFactor [0, 1, 4, 5] 1 5 true 6).eval z := by
  have hB := boundaryBounds_of_min hA hmin
  have hV := octagon_convex hA
  have hquad : ConvexQuad (V 0) (V 1) (V 4) (V 5) :=
    ⟨hV 0 1 4 (by decide) (by decide), hV 1 4 5 (by decide) (by decide),
      by rw [sarea_cycle]; exact hV 0 4 5 (by decide) (by decide),
      by rw [← sarea_cycle]; exact hV 0 1 5 (by decide) (by decide)⟩
  have hsub : 93 / 2000 ≤ minTriangleArea ![V 0, V 1, V 4, V 5, O, P] :=
    min_sub hmin _ ![0, 1, 4, 5, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  let W := 2 * quadArea (V 0) (V 1) (V 4) (V 5)
  have hW₀ : 0 < W := mul_pos (by norm_num) hquad.quadArea_pos
  have eqW : W = 1 - (e - a) * (f - b) := by
    change 2 * quadArea (0, a) (b, 0) (1, e) (f, 1) = _
    unfold quadArea sarea
    ring
  have hW : W ≤ 1 := by
    rw [eqW]
    have hEA : 0 ≤ e - a := by linarith only [hB.overlap_rational.1]
    have hFB : 0 ≤ f - b := by linarith only [hB.overlap_rational.2.2.1]
    linarith only [mul_nonneg hEA hFB]
  have hh := (QuadrilateralSpread.abs_diagonal_spread (s := 93 / 1000) (by norm_num)
    hquad C.o_abef C.p_abef (mul_neg_of_pos_of_neg C.bfo C.bfp)
    (mul_neg_of_pos_of_neg C.aeo C.aep) (by convert hsub using 1; norm_num)).2
  have hr : (1 / 11 : ℝ) ≤ (93 / 1000) / W := (le_div_iff₀ hW₀).2 (by linarith only [hW])
  apply spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 1) (c₀ := 4) (d₀ := 5)
    (i := 1) (j := 5) true 6
  change (6 : ℝ) * (93 / 1000) + |sarea (V 5) O P - sarea (V 1) O P| ≤ W
  exact hh hr

private theorem convex_boundary_quad (hA : EightAnchors a b c d e f g h)
    {i j k l : Fin 8} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ConvexQuad (V i) (V j) (V k) (V l) := by
  have hoc := octagon_convex hA
  exact ⟨hoc i j k hij hjk, hoc j k l hjk hkl,
    by rw [sarea_cycle]; exact hoc i k l (hij.trans hjk) hkl,
    by rw [← sarea_cycle]; exact hoc i j l hij (hjk.trans hkl)⟩

private theorem rowE_occupancy (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea Q) (hO : InOpenSquare O) (hP : InOpenSquare P)
    (B : SideLinePlacement a b c d e f g h O P) (C : SideContainedPlacement a b c d e f g h O P)
    (hbgo : 0 < sarea (V 1) (V 6) O) (hbho : 0 < sarea (V 1) (V 7) O) :
    (0 ≤ (occupancyFactor [0, 1, 4, 7] 2).eval z) ∧
    (0 ≤ (occupancyFactor [0, 1, 6, 7] 1).eval z) ∧
    (0 ≤ (occupancyFactor [0, 1, 7] 1).eval z) ∧
    (0 ≤ (occupancyFactor [0, 3, 4, 7] 2).eval z) ∧
    (0 ≤ (occupancyFactor [0, 3, 4] 1).eval z) ∧
    (0 ≤ (occupancyFactor [0, 3, 7] 1).eval z) := by
  have oin := eightConfig_first_inPolygon hA hO hmin
  have pin := eightConfig_second_inPolygon hA hP hmin
  have ⟨abh, _, dho⟩ := above_CH_DH_of_BHO hA hO hmin hbho
  have heho := B.arcO 4 7 (by decide) (Or.inr (by decide))
  have hehp := B.arcP 4 7 (by decide) (Or.inr (by decide))
  have hado := B.arcO 0 3 (by decide) (Or.inl (by decide))
  have hadp := B.arcP 0 3 (by decide) (Or.inl (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply quad_occupancyFactor_two_nonneg (i := 0) (j := 1) (l := 4) (m := 7) (k := 8) (n := 9)
    · exact min_sub hmin _ ![0, 1, 4, 7, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact convex_boundary_quad hA (i := 0) (j := 1) (k := 4) (l := 7) (by decide) (by decide) (by decide)
    · exact ⟨oin 0, B.beo, heho, oin 7⟩
    · exact ⟨pin 0, C.bep, hehp, pin 7⟩
  · apply quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (m := 7) (k := 8)
    · exact min_sub hmin _ ![0, 1, 6, 7, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact ⟨oin 0, hbgo, oin 6, oin 7⟩
  · apply triangle_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 7) (k := 8)
    · exact min_sub hmin _ ![0, 1, 7, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact abh
  · apply quad_occupancyFactor_two_nonneg (i := 0) (j := 3) (l := 4) (m := 7) (k := 8) (n := 9)
    · exact min_sub hmin _ ![0, 3, 4, 7, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact convex_boundary_quad hA (i := 0) (j := 3) (k := 4) (l := 7) (by decide) (by decide) (by decide)
    · exact ⟨hado, oin 3, heho, oin 7⟩
    · exact ⟨hadp, pin 3, hehp, pin 7⟩
  · apply triangle_occupancyFactor_one_nonneg (i := 0) (j := 3) (l := 4) (k := 9)
    · exact min_sub hmin _ ![0, 3, 4, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact ⟨hadp, pin 3, strict_reverse C.aep⟩
  · apply triangle_occupancyFactor_one_nonneg (i := 0) (j := 3) (l := 7) (k := 8)
    · exact min_sub hmin _ ![0, 3, 7, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
    · exact ⟨hado, dho, oin 7⟩

private theorem rowR_BEH (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (B : SideLinePlacement a b c d e f g h O P) (C : SideContainedPlacement a b c d e f g h O P)
    (hbho : sarea (V 1) (V 7) O < 0) : 0 ≤ (occupancyFactor [1, 4, 7] 2).eval z := by
  apply triangle_occupancyFactor_two_nonneg (i := 1) (j := 4) (l := 7) (k := 8) (m := 9)
  · exact min_sub hmin _ ![1, 4, 7, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  · exact ⟨B.beo, B.arcO 4 7 (by decide) (Or.inr (by decide)), strict_reverse hbho⟩
  · exact ⟨C.bep, B.arcP 4 7 (by decide) (Or.inr (by decide)), strict_reverse B.bhp⟩

private theorem rowR_ADF (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (B : SideLinePlacement a b c d e f g h O P) (C : SideContainedPlacement a b c d e f g h O P)
    (hdfp : 0 < sarea (V 3) (V 5) P) : 0 ≤ (occupancyFactor [0, 3, 5] 2).eval z := by
  apply triangle_occupancyFactor_two_nonneg (i := 0) (j := 3) (l := 5) (k := 8) (m := 9)
  · exact min_sub hmin _ ![0, 3, 5, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  · exact ⟨B.arcO 0 3 (by decide) (Or.inl (by decide)), B.dfo, strict_reverse C.afo⟩
  · exact ⟨B.arcP 0 3 (by decide) (Or.inl (by decide)), hdfp, strict_reverse B.afp⟩

private theorem excludeRowC (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (B : SideLinePlacement a b c d e f g h O P)
    (C : SideContainedPlacement a b c d e f g h O P)
    (hbgo : sarea (V 1) (V 6) O < 0)
    (hcfp : 0 < sarea (V 2) (V 5) P) : False := by
  have bounds := boundaryBounds_of_min hA hmin
  have affinePart (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg bounds hmin hO.mem hP.mem hline i hi
  have hoc := octagon_convex hA
  apply rowC_false z (unitCoordinates_mem (literalCoordinates_mem bounds hmin hO.mem hP.mem))
  simp only [factorsC, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) hmin true (hoc 0 1 2 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 8)
      (by decide) (by decide) (by decide) hmin true (C.aeo).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin false (C.aep).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8)
      (by decide) (by decide) (by decide) hmin false (C.afo).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 7)
      (by decide) (by decide) (by decide) hmin true (hoc 0 6 7 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin false (negativeOP hmin hline 0 (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3)
      (by decide) (by decide) (by decide) hmin true (hoc 1 2 3 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin true (C.bep).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8)
      (by decide) (by decide) (by decide) hmin false (hbgo).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4)
      (by decide) (by decide) (by decide) hmin true (hoc 2 3 4 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 9)
      (by decide) (by decide) (by decide) hmin true (B.arcP 2 3 (by decide) (Or.inl (by decide))).le
  · exact triangleFactor_nonneg (i := 2) (j := 5) (l := 9)
      (by decide) (by decide) (by decide) hmin true (hcfp).le
  · exact triangleFactor_nonneg (i := 3) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin false (negativeOP hmin hline 3 (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 6)
      (by decide) (by decide) (by decide) hmin true (hoc 4 5 6 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin true (positiveOP hline 4 (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7)
      (by decide) (by decide) (by decide) hmin true (hoc 5 6 7 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 6) (j := 7) (l := 8)
      (by decide) (by decide) (by decide) hmin true (B.arcO 6 7 (by decide) (Or.inr (by decide))).le
  · exact triangleFactor_nonneg (i := 7) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin true (positiveOP hline 7 (by decide)).le
  · exact affinePart 0 (by decide)
  · exact affinePart 1 (by decide)
  · exact affinePart 10 (by decide)
  · exact affinePart 11 (by decide)
  · exact affinePart 12 (by decide)
  · exact affinePart 13 (by decide)
  · exact affinePart 14 (by decide)
  · exact affinePart 15 (by decide)
  · exact affinePart 16 (by decide)
  · exact affinePart 17 (by decide)
  · exact affinePart 18 (by decide)
  · exact affinePart 19 (by decide)
  · exact affinePart 2 (by decide)
  · exact affinePart 20 (by decide)
  · exact affinePart 21 (by decide)
  · exact affinePart 22 (by decide)
  · exact affinePart 23 (by decide)
  · exact affinePart 24 (by decide)
  · exact affinePart 25 (by decide)
  · exact affinePart 26 (by decide)
  · exact affinePart 27 (by decide)
  · exact affinePart 28 (by decide)
  · exact affinePart 29 (by decide)
  · exact affinePart 3 (by decide)
  · exact affinePart 30 (by decide)
  · exact affinePart 31 (by decide)
  · exact affinePart 32 (by decide)
  · exact affinePart 33 (by decide)
  · exact affinePart 34 (by decide)
  · exact affinePart 35 (by decide)
  · exact affinePart 36 (by decide)
  · exact affinePart 37 (by decide)
  · exact affinePart 38 (by decide)
  · exact affinePart 39 (by decide)
  · exact affinePart 4 (by decide)
  · exact affinePart 5 (by decide)
  · exact affinePart 6 (by decide)
  · exact affinePart 7 (by decide)
  · exact affinePart 8 (by decide)
  · exact affinePart 9 (by decide)
  · exact spreadABEF hA hmin C

private theorem excludeRowE (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (B : SideLinePlacement a b c d e f g h O P)
    (C : SideContainedPlacement a b c d e f g h O P)
    (hbgo : 0 < sarea (V 1) (V 6) O)
    (hbho : 0 < sarea (V 1) (V 7) O) : False := by
  have bounds := boundaryBounds_of_min hA hmin
  have affinePart (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg bounds hmin hO.mem hP.mem hline i hi
  have hoc := octagon_convex hA
  have oin := eightConfig_first_inPolygon hA hO hmin
  have pin := eightConfig_second_inPolygon hA hP hmin
  have occ := rowE_occupancy hA hmin hO hP B C hbgo hbho
  apply rowE_false z (unitCoordinates_mem (literalCoordinates_mem bounds hmin hO.mem hP.mem))
  simp only [factorsE, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) hmin true (hoc 0 1 2 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 8)
      (by decide) (by decide) (by decide) hmin true (oin 0).le
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 9)
      (by decide) (by decide) (by decide) hmin true (pin 0).le
  · exact triangleFactor_nonneg (i := 0) (j := 3) (l := 9)
      (by decide) (by decide) (by decide) hmin true (B.arcP 0 3 (by decide) (Or.inl (by decide))).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 8)
      (by decide) (by decide) (by decide) hmin true (C.aeo).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin false (C.aep).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8)
      (by decide) (by decide) (by decide) hmin false (C.afo).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 7)
      (by decide) (by decide) (by decide) hmin true (hoc 0 6 7 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin false (negativeOP hmin hline 0 (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3)
      (by decide) (by decide) (by decide) hmin true (hoc 1 2 3 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 9)
      (by decide) (by decide) (by decide) hmin true (pin 1).le
  · exact triangleFactor_nonneg (i := 1) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin true (C.bep).le
  · exact triangleFactor_nonneg (i := 1) (j := 5) (l := 9)
      (by decide) (by decide) (by decide) hmin false (C.bfp).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8)
      (by decide) (by decide) (by decide) hmin true (hbgo).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8)
      (by decide) (by decide) (by decide) hmin true (hbho).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4)
      (by decide) (by decide) (by decide) hmin true (hoc 2 3 4 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 7) (l := 9)
      (by decide) (by decide) (by decide) hmin false (B.chp).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin true (pin 3).le
  · exact triangleFactor_nonneg (i := 3) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin false (negativeOP hmin hline 3 (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 7) (l := 9)
      (by decide) (by decide) (by decide) hmin true (B.arcP 4 7 (by decide) (Or.inr (by decide))).le
  · exact triangleFactor_nonneg (i := 4) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin true (positiveOP hline 4 (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7)
      (by decide) (by decide) (by decide) hmin true (hoc 5 6 7 (by decide) (by decide)).le
  · exact occ.1
  · exact occ.2.1
  · exact occ.2.2.1
  · exact occ.2.2.2.1
  · exact occ.2.2.2.2.1
  · exact occ.2.2.2.2.2
  · exact triangleFactor_nonneg (i := 7) (j := 0) (l := 8)
      (by decide) (by decide) (by decide) hmin true (oin 7).le
  · exact capFactor_nonneg (i := 0) (j := 4) (l := 5) (sarea_AEF_lt hA hmin).le
  · exact affinePart 0 (by decide)
  · exact affinePart 1 (by decide)
  · exact affinePart 10 (by decide)
  · exact affinePart 11 (by decide)
  · exact affinePart 12 (by decide)
  · exact affinePart 14 (by decide)
  · exact affinePart 15 (by decide)
  · exact affinePart 16 (by decide)
  · exact affinePart 17 (by decide)
  · exact affinePart 18 (by decide)
  · exact affinePart 19 (by decide)
  · exact affinePart 2 (by decide)
  · exact affinePart 20 (by decide)
  · exact affinePart 21 (by decide)
  · exact affinePart 22 (by decide)
  · exact affinePart 23 (by decide)
  · exact affinePart 24 (by decide)
  · exact affinePart 25 (by decide)
  · exact affinePart 26 (by decide)
  · exact affinePart 27 (by decide)
  · exact affinePart 28 (by decide)
  · exact affinePart 29 (by decide)
  · exact affinePart 3 (by decide)
  · exact affinePart 30 (by decide)
  · exact affinePart 31 (by decide)
  · exact affinePart 32 (by decide)
  · exact affinePart 33 (by decide)
  · exact affinePart 34 (by decide)
  · exact affinePart 36 (by decide)
  · exact affinePart 37 (by decide)
  · exact affinePart 38 (by decide)
  · exact affinePart 39 (by decide)
  · exact affinePart 5 (by decide)
  · exact affinePart 6 (by decide)
  · exact affinePart 7 (by decide)
  · exact affinePart 8 (by decide)
  · exact affinePart 9 (by decide)
  · exact spreadABEF hA hmin C

private theorem excludeRowRNeg (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (B : SideLinePlacement a b c d e f g h O P)
    (C : SideContainedPlacement a b c d e f g h O P)
    (hbgo : 0 < sarea (V 1) (V 6) O)
    (hbho : sarea (V 1) (V 7) O < 0)
    (hdfp : 0 < sarea (V 3) (V 5) P)
    (hcfp : sarea (V 2) (V 5) P < 0) : False := by
  have bounds := boundaryBounds_of_min hA hmin
  have affinePart (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg bounds hmin hO.mem hP.mem hline i hi
  have hoc := octagon_convex hA
  have oin := eightConfig_first_inPolygon hA hO hmin
  have pin := eightConfig_second_inPolygon hA hP hmin
  apply rowRNeg_false z (unitCoordinates_mem (literalCoordinates_mem bounds hmin hO.mem hP.mem))
  simp only [factorsRNeg, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) hmin true (hoc 0 1 2 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 8)
      (by decide) (by decide) (by decide) hmin true (C.aeo).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin false (C.aep).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8)
      (by decide) (by decide) (by decide) hmin false (C.afo).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 7)
      (by decide) (by decide) (by decide) hmin true (hoc 0 6 7 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin false (negativeOP hmin hline 0 (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3)
      (by decide) (by decide) (by decide) hmin true (hoc 1 2 3 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin true (C.bep).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8)
      (by decide) (by decide) (by decide) hmin true (hbgo).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8)
      (by decide) (by decide) (by decide) hmin false (hbho).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4)
      (by decide) (by decide) (by decide) hmin true (hoc 2 3 4 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 5) (l := 9)
      (by decide) (by decide) (by decide) hmin false (hcfp).le
  · exact triangleFactor_nonneg (i := 3) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin true (pin 3).le
  · exact triangleFactor_nonneg (i := 3) (j := 5) (l := 9)
      (by decide) (by decide) (by decide) hmin true (hdfp).le
  · exact triangleFactor_nonneg (i := 3) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin false (negativeOP hmin hline 3 (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 6)
      (by decide) (by decide) (by decide) hmin true (hoc 4 5 6 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin true (positiveOP hline 4 (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7)
      (by decide) (by decide) (by decide) hmin true (hoc 5 6 7 (by decide) (by decide)).le
  · exact rowR_ADF hmin B C hdfp
  · exact triangleFactor_nonneg (i := 7) (j := 0) (l := 8)
      (by decide) (by decide) (by decide) hmin true (oin 7).le
  · exact rowR_BEH hmin B C hbho
  · exact triangleFactor_nonneg (i := 7) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin true (positiveOP hline 7 (by decide)).le
  · exact affinePart 0 (by decide)
  · exact affinePart 1 (by decide)
  · exact affinePart 10 (by decide)
  · exact affinePart 11 (by decide)
  · exact affinePart 12 (by decide)
  · exact affinePart 13 (by decide)
  · exact affinePart 14 (by decide)
  · exact affinePart 15 (by decide)
  · exact affinePart 16 (by decide)
  · exact affinePart 17 (by decide)
  · exact affinePart 18 (by decide)
  · exact affinePart 19 (by decide)
  · exact affinePart 2 (by decide)
  · exact affinePart 20 (by decide)
  · exact affinePart 21 (by decide)
  · exact affinePart 22 (by decide)
  · exact affinePart 23 (by decide)
  · exact affinePart 24 (by decide)
  · exact affinePart 25 (by decide)
  · exact affinePart 26 (by decide)
  · exact affinePart 27 (by decide)
  · exact affinePart 28 (by decide)
  · exact affinePart 29 (by decide)
  · exact affinePart 3 (by decide)
  · exact affinePart 30 (by decide)
  · exact affinePart 31 (by decide)
  · exact affinePart 32 (by decide)
  · exact affinePart 33 (by decide)
  · exact affinePart 34 (by decide)
  · exact affinePart 36 (by decide)
  · exact affinePart 37 (by decide)
  · exact affinePart 38 (by decide)
  · exact affinePart 39 (by decide)
  · exact affinePart 4 (by decide)
  · exact affinePart 5 (by decide)
  · exact affinePart 6 (by decide)
  · exact affinePart 7 (by decide)
  · exact affinePart 8 (by decide)
  · exact affinePart 9 (by decide)
  · exact spreadABEF hA hmin C

private theorem excludeRowRPos (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (B : SideLinePlacement a b c d e f g h O P)
    (C : SideContainedPlacement a b c d e f g h O P)
    (hbgo : 0 < sarea (V 1) (V 6) O)
    (hbho : sarea (V 1) (V 7) O < 0)
    (hcfp : 0 < sarea (V 2) (V 5) P) : False := by
  have bounds := boundaryBounds_of_min hA hmin
  have affinePart (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg bounds hmin hO.mem hP.mem hline i hi
  have hoc := octagon_convex hA
  have oin := eightConfig_first_inPolygon hA hO hmin
  apply rowRPos_false z (unitCoordinates_mem (literalCoordinates_mem bounds hmin hO.mem hP.mem))
  simp only [factorsRPos, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩
  · exact triangleFactor_nonneg (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) hmin true (hoc 0 1 2 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 8)
      (by decide) (by decide) (by decide) hmin true (C.aeo).le
  · exact triangleFactor_nonneg (i := 0) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin false (C.aep).le
  · exact triangleFactor_nonneg (i := 0) (j := 5) (l := 8)
      (by decide) (by decide) (by decide) hmin false (C.afo).le
  · exact triangleFactor_nonneg (i := 0) (j := 6) (l := 7)
      (by decide) (by decide) (by decide) hmin true (hoc 0 6 7 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 0) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin false (negativeOP hmin hline 0 (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 2) (l := 3)
      (by decide) (by decide) (by decide) hmin true (hoc 1 2 3 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 1) (j := 4) (l := 9)
      (by decide) (by decide) (by decide) hmin true (C.bep).le
  · exact triangleFactor_nonneg (i := 1) (j := 5) (l := 9)
      (by decide) (by decide) (by decide) hmin false (C.bfp).le
  · exact triangleFactor_nonneg (i := 1) (j := 6) (l := 8)
      (by decide) (by decide) (by decide) hmin true (hbgo).le
  · exact triangleFactor_nonneg (i := 1) (j := 7) (l := 8)
      (by decide) (by decide) (by decide) hmin false (hbho).le
  · exact triangleFactor_nonneg (i := 2) (j := 3) (l := 4)
      (by decide) (by decide) (by decide) hmin true (hoc 2 3 4 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 2) (j := 5) (l := 9)
      (by decide) (by decide) (by decide) hmin true (hcfp).le
  · exact triangleFactor_nonneg (i := 3) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin false (negativeOP hmin hline 3 (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 5) (l := 6)
      (by decide) (by decide) (by decide) hmin true (hoc 4 5 6 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 4) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin true (positiveOP hline 4 (by decide)).le
  · exact triangleFactor_nonneg (i := 5) (j := 6) (l := 7)
      (by decide) (by decide) (by decide) hmin true (hoc 5 6 7 (by decide) (by decide)).le
  · exact triangleFactor_nonneg (i := 7) (j := 0) (l := 8)
      (by decide) (by decide) (by decide) hmin true (oin 7).le
  · exact rowR_BEH hmin B C hbho
  · exact triangleFactor_nonneg (i := 7) (j := 8) (l := 9)
      (by decide) (by decide) (by decide) hmin true (positiveOP hline 7 (by decide)).le
  · exact affinePart 0 (by decide)
  · exact affinePart 1 (by decide)
  · exact affinePart 10 (by decide)
  · exact affinePart 11 (by decide)
  · exact affinePart 12 (by decide)
  · exact affinePart 13 (by decide)
  · exact affinePart 14 (by decide)
  · exact affinePart 15 (by decide)
  · exact affinePart 16 (by decide)
  · exact affinePart 17 (by decide)
  · exact affinePart 18 (by decide)
  · exact affinePart 19 (by decide)
  · exact affinePart 2 (by decide)
  · exact affinePart 20 (by decide)
  · exact affinePart 21 (by decide)
  · exact affinePart 22 (by decide)
  · exact affinePart 23 (by decide)
  · exact affinePart 24 (by decide)
  · exact affinePart 25 (by decide)
  · exact affinePart 26 (by decide)
  · exact affinePart 27 (by decide)
  · exact affinePart 28 (by decide)
  · exact affinePart 29 (by decide)
  · exact affinePart 3 (by decide)
  · exact affinePart 30 (by decide)
  · exact affinePart 31 (by decide)
  · exact affinePart 32 (by decide)
  · exact affinePart 33 (by decide)
  · exact affinePart 34 (by decide)
  · exact affinePart 35 (by decide)
  · exact affinePart 36 (by decide)
  · exact affinePart 37 (by decide)
  · exact affinePart 38 (by decide)
  · exact affinePart 39 (by decide)
  · exact affinePart 5 (by decide)
  · exact affinePart 6 (by decide)
  · exact affinePart 7 (by decide)
  · exact affinePart 8 (by decide)
  · exact affinePart 9 (by decide)
  · exact spreadABEF hA hmin C

private theorem halfTurn_abef (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (C : SideContainedPlacement a b c d e f g h O P)
    (hcfp : sarea (V 2) (V 5) P < 0) :
    ∃ (a' b' c' d' e' f' g' h' : ℝ) (O' P' : Point),
      EightAnchors a' b' c' d' e' f' g' h' ∧ InOpenSquare O' ∧ InOpenSquare P' ∧
      93 / 2000 ≤ minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' P') ∧
      lineWord (octagon a' b' c' d' e' f' g' h') O' P' = LineClass.sideFour.word ∧
      SideLinePlacement a' b' c' d' e' f' g' h' O' P' ∧
      SideContainedPlacement a' b' c' d' e' f' g' h' O' P' ∧
      0 < sarea (b', 0) (g', 1) O' ∧
      (sarea (V 3) (V 5) P < 0 → 0 < sarea (b', 0) (0, h') O') := by
  obtain ⟨a', b', c', d', e', f', g', h', hA', hO', hP', hm', hw, hv⟩ :=
    sideFour_reorient false true 2 (by funext i; fin_cases i <;> decide) hA hO hP hmin hline
  let O' := (symOf false 2).apply P
  let P' := (symOf false 2).apply O
  let V' := octagon a' b' c' d' e' f' g' h'
  have sO (i j : Fin 8) : sarea (V' i) (V' j) O' =
      sarea (V (labelPerm false 2 i)) (V (labelPerm false 2 j)) P := by
    dsimp only [V', O']
    rw [hv i, hv j, symOf_sarea]
    simp
  have sP (i j : Fin 8) : sarea (V' i) (V' j) P' =
      sarea (V (labelPerm false 2 i)) (V (labelPerm false 2 j)) O := by
    dsimp only [V', P']
    rw [hv i, hv j, symOf_sarea]
    simp
  have hafo : sarea (V' 0) (V' 5) O' < 0 := by
    rw [sO]
    change sarea (V 4) (V 1) P < 0
    rw [sarea_swap₁₂]
    exact neg_neg_of_pos C.bep
  have hbep : 0 < sarea (V' 1) (V' 4) P' := by
    rw [sP]
    change 0 < sarea (V 5) (V 0) O
    exact strict_reverse C.afo
  have B' := sideLinePlacement hA' hO' hP' hm' hw
  have hq := abef_of_tests B' hafo hbep
  have C' := sideContainedPlacement hA' hO' hP' hm' B' hq.1 hq.2
  have hbgo' : 0 < sarea (V' 1) (V' 6) O' := by
    rw [sO]
    change 0 < sarea (V 5) (V 2) P
    exact strict_reverse hcfp
  have hbho' (hdfp : sarea (V 3) (V 5) P < 0) : 0 < sarea (V' 1) (V' 7) O' := by
    rw [sO]
    change 0 < sarea (V 5) (V 3) P
    exact strict_reverse hdfp
  exact ⟨a', b', c', d', e', f', g', h', O', P', hA', hO', hP', hm', hw, B', C', hbgo', hbho'⟩

private theorem exclude_of_BGO_pos (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (B : SideLinePlacement a b c d e f g h O P) (C : SideContainedPlacement a b c d e f g h O P)
    (hbgo : 0 < sarea (V 1) (V 6) O) : False := by
  rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 1) (j := 7) (by decide)).1 with hbho | hbho
  · rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 3) (j := 5) (by decide)).2 with hdfp | hdfp
    · have hcfp : sarea (V 2) (V 5) P < 0 := by
        by_contra! he
        obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he₁, hg, hgf, hf⟩ := hA
        exact (not_lt_of_gt (sarea_DF_pos_of_CF_nonneg hc hd (hde.trans he₁) hf hP he)) hdfp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hA', hO', hP', hm', hw, B', C', hbgo', hbh⟩ :=
        halfTurn_abef hA hO hP hmin hline C hcfp
      exact excludeRowE hA' hO' hP' hm' hw B' C' hbgo' (hbh hdfp)
    · rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 2) (j := 5) (by decide)).2 with hcfp | hcfp
      · exact excludeRowRNeg hA hO hP hmin hline B C hbgo hbho hdfp hcfp
      · exact excludeRowRPos hA hO hP hmin hline B C hbgo hbho hcfp
  · exact excludeRowE hA hO hP hmin hline B C hbgo hbho

/-- The side-line class cannot have both points in ABEF. -/
theorem excluded_abef (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (hafo : sarea (V 0) (V 5) O < 0) (hbep : 0 < sarea (V 1) (V 4) P) : False := by
  have B := sideLinePlacement hA hO hP hmin hline
  obtain ⟨ho, hp⟩ := abef_of_tests B hafo hbep
  have C := sideContainedPlacement hA hO hP hmin B ho hp
  rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 1) (j := 6) (by decide)).1 with hbgo | hbgo
  · rcases lt_or_gt_of_ne (point_edge_ne_zero hmin (i := 2) (j := 5) (by decide)).2 with hcfp | hcfp
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hA', hO', hP', hm', hw, B', C', hbgo', _⟩ :=
        halfTurn_abef hA hO hP hmin hline C hcfp
      exact exclude_of_BGO_pos hA' hO' hP' hm' hw B' C' hbgo'
    · exact excludeRowC hA hO hP hmin hline B C hbgo hcfp
  · exact exclude_of_BGO_pos hA hO hP hmin hline B C hbgo

/-- Horizontal reflection reduces CDGH to ABEF. -/
theorem excluded_cdgh (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hline : lineWord V O P = LineClass.sideFour.word)
    (hcho : sarea (V 2) (V 7) O < 0) (hdgp : 0 < sarea (V 3) (V 6) P) : False := by
  obtain ⟨a', b', c', d', e', f', g', h', hA', hO', hP', hm', hw, hv⟩ :=
    sideFour_reorient true false 3 (by funext i; fin_cases i <;> decide) hA hO hP hmin hline
  let O' := (symOf true 3).apply O
  let P' := (symOf true 3).apply P
  let V' := octagon a' b' c' d' e' f' g' h'
  have hafo : sarea (V' 0) (V' 5) O' < 0 := by
    dsimp only [V', O']
    rw [hv 0, hv 5, symOf_sarea]
    simp only [↓reduceIte, neg_one_mul]
    change -sarea (V 7) (V 2) O < 0
    rwa [sarea_swap₁₂, neg_neg]
  have hbep : 0 < sarea (V' 1) (V' 4) P' := by
    dsimp only [V', P']
    rw [hv 1, hv 4, symOf_sarea]
    simp only [↓reduceIte, neg_one_mul]
    change 0 < -sarea (V 6) (V 3) P
    rwa [sarea_swap₁₂, neg_neg]
  exact excluded_abef hA' hO' hP' hm' hw hafo hbep

end Rows

end Heilbronn.Ten.EightBoundary.Tables.SideContained
