module

public import Heilbronn.Ten.EightBoundary.CornerOblique
public import Heilbronn.Ten.EightBoundary.Tables.CornerOblique
public import Heilbronn.Ten.EightBoundary.Tables.Geometry

/-!
# Closing the seven corner-edge oblique branches

The geometric factors of the seven tables in `n10/hand/N8_CORNER_OBLIQUE.md`
come from the cyclic contacts, the interior line, and the signs of the
three remaining oblique triangles.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables

open Cert Cert.Expr
open Heilbronn.Nine.RadialCatalogue (InPolygon)
open Heilbronn.Nine.QuadrilateralHull (quadArea)

section Coordinates

variable {a b c d e f g h : ℝ} {O P : Point}

local notation "Q" => eightConfig a b c d e f g h O P
local notation "V" => octagon a b c d e f g h
local notation "z" => unitCoordinates (literalCoordinates a b c d e f g h O P)

set_option maxHeartbeats 1400000 in
/-- The corner-edge representative with negative ADO is incompatible with the
competitive triangle threshold. -/
theorem cornerFour_ado_negative_false (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hm : 93 / 2000 ≤ minTriangleArea Q)
    (hw : lineWord V O P = LineClass.cornerFour.word)
    (hAD : sarea (Q 0) (Q 3) (Q 8) < 0) : False := by
  have hs : 0 < minTriangleArea Q := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
  have hnz := nonzero_line_at_contacts hs
  have B := boundaryBounds_of_min hA hm
  have hz := unitCoordinates_mem (literalCoordinates_mem B hm hO.mem hP.mem)
  have hV := octagon_convex hA
  have hOi := eightConfig_first_inPolygon hA hO hm
  have hPi := eightConfig_second_inPolygon hA hP hm
  have arcs := cornerFour_arcSigns hV hOi hPi hw hnz
  have diags := cornerFour_diagonalSigns hA hO hP hm hw
  have sides := cornerFour_sideSigns hA hO hP hm hw
  have opPos (i : Fin 8) (hi : LineClass.cornerFour.word i = true) : 0 < sarea (V i) O P := by
    rw [← sarea_cycle]
    exact lineWord_true.1 ((congrFun hw i).trans hi)
  have opNeg (i : Fin 8) (hi : LineClass.cornerFour.word i = false) : sarea (V i) O P < 0 := by
    rw [← sarea_cycle]
    exact (lineWord_false (hnz i)).1 ((congrFun hw i).trans hi)
  have hAffine (i : ℕ) (hi : i < 36) := base_affineFactor_nonneg B hm hO.mem hP.mem .cornerEdge i hi
  obtain ⟨hGapX, hGapY⟩ := cornerFour_coordinate_gaps hA hm hw
  have hL36 : 0 ≤ (affineFactor .cornerEdge 36).eval z := by
    norm_num [affineFactor, displacementX, literalCoordinates, threshold]
    unfold boundaryThreshold at hGapX
    linarith only [hGapX]
  have hL37 : 0 ≤ (affineFactor .cornerEdge 37).eval z := by
    norm_num [affineFactor, displacementY, literalCoordinates, threshold]
    unfold boundaryThreshold at hGapY
    linarith only [hGapY]
  have hCapAEF := sarea_AEF_lt hA hm
  obtain ⟨hCap0, hCap1, hCap2, hCap3, hCap4, hCap5, hCap6⟩ := sarea_symmetry_caps hA hm
  obtain ⟨hSprX, hSprY⟩ := cornerFour_spreads hA hO hP hm hw
  have hSprBF : (6 : ℝ) * (93 / 1000) + |sarea (Q 5) O P - sarea (Q 1) O P| ≤
      2 * quadArea (Q 0) (Q 1) (Q 4) (Q 5) := by
    change 6 * (93 / 1000) + |sarea (V 5) O P - sarea (V 1) O P| ≤ _
    rw [abs_of_pos (sub_pos.mpr ((opNeg 1 rfl).trans (opPos 5 rfl)))]
    change _ ≤ 2 * quadArea (0, a) (b, 0) (1, e) (f, 1)
    change 6 * (93 / 1000) + (sarea (f, 1) O P - sarea (b, 0) O P) ≤ _
    unfold quadArea sarea
    unfold boundaryThreshold at hSprX
    linarith only [hSprX]
  have hSprAE : (6 : ℝ) * (93 / 1000) + |sarea (Q 4) O P - sarea (Q 0) O P| ≤
      2 * quadArea (Q 0) (Q 1) (Q 4) (Q 5) := by
    change 6 * (93 / 1000) + |sarea (V 4) O P - sarea (V 0) O P| ≤ _
    rw [abs_of_neg (sub_neg.mpr ((opNeg 4 rfl).trans (opPos 0 rfl)))]
    change 6 * (93 / 1000) + -(sarea (1, e) O P - sarea (0, a) O P) ≤
      2 * quadArea (0, a) (b, 0) (1, e) (f, 1)
    unfold quadArea sarea
    unfold boundaryThreshold at hSprY
    linarith only [hSprY]
  obtain ⟨r, hr⟩ := cornerObliqueRow_exhaustive hs
  fin_cases r
  · obtain ⟨hBGO, hCFP⟩ := hr
    apply CornerOblique.row1_false z hz
    simp only [CornerOblique.factors1, List.forall_mem_cons]
    exact ⟨
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 2) (m := 3) (k := 8)
      (by apply min_sub hm _ ![0, 1, 2, 3, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hOi 0), (arcs.negativeArc 0 1 (by decide)).1, (arcs.negativeArc 1 2 (by decide)).1, (show 0 < sarea (Q 3) (Q 0) (Q 8) from by have hs : sarea (Q 0) (Q 3) (Q 8) < 0 := hAD; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hm _ ![0, 1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hOi 0), hBGO, (arcs.positiveArc 1 2 (by decide)).1, (arcs.positiveArc 2 3 (by decide)).1⟩),
      (quad_occupancyFactor_one_nonneg (i := 1) (j := 2) (l := 5) (m := 6) (k := 9)
      (by apply min_sub hm _ ![1, 2, 5, 6, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 0 1 (by decide)).2, hCFP, (arcs.positiveArc 0 1 (by decide)).2, (show 0 < sarea (Q 6) (Q 1) (Q 9) from by have hs : sarea (Q 1) (Q 6) (Q 9) < 0 := sides.bgp; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (triangle_occupancyFactor_one_nonneg (i := 1) (j := 2) (l := 5) (k := 9)
      (by apply min_sub hm _ ![1, 2, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 0 1 (by decide)).2, hCFP, (show 0 < sarea (Q 5) (Q 1) (Q 9) from by have hs : sarea (Q 1) (Q 5) (Q 9) < 0 := diags.bfp; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (hAffine 0 (by decide)),
      (hAffine 1 (by decide)),
      (hAffine 10 (by decide)),
      (hAffine 11 (by decide)),
      (hAffine 12 (by decide)),
      (hAffine 13 (by decide)),
      (hAffine 14 (by decide)),
      (hAffine 15 (by decide)),
      (hAffine 16 (by decide)),
      (hAffine 18 (by decide)),
      (hAffine 2 (by decide)),
      (hAffine 21 (by decide)),
      (hAffine 22 (by decide)),
      (hAffine 23 (by decide)),
      (hAffine 24 (by decide)),
      (hAffine 25 (by decide)),
      (hAffine 26 (by decide)),
      (hAffine 27 (by decide)),
      (hAffine 28 (by decide)),
      (hAffine 29 (by decide)),
      (hAffine 3 (by decide)),
      (hAffine 30 (by decide)),
      (hAffine 31 (by decide)),
      (hAffine 32 (by decide)),
      (hAffine 33 (by decide)),
      (hAffine 34 (by decide)),
      (hAffine 35 (by decide)),
      hL36,
      hL37,
      (hAffine 4 (by decide)),
      (hAffine 5 (by decide)),
      (hAffine 6 (by decide)),
      (hAffine 7 (by decide)),
      (hAffine 8 (by decide)),
      (hAffine 9 (by decide)),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hm true ((hOi 0)).le),
      (triangleFactor_nonneg (i := 0) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (diags.aep).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 8) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 0 1 (by decide)).1).le),
      (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true (hBGO).le),
      (triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 2 3 4 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true (hCFP).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 2 3 (by decide)).2).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 4)).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.positiveArc 0 1 (by decide)).2).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 8) (by decide) (by decide) (by decide) hm false (hAD).le),
      (triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false ((show sarea (Q 0) (Q 7) (Q 8) < 0 from by have hs : 0 < sarea (Q 7) (Q 0) (Q 8) := (arcs.positiveArc 2 3 (by decide)).1; unfold sarea at hs ⊢; linarith only [hs])).le),
      (triangleFactor_nonneg (i := 1) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (diags.bfp).le),
      List.forall_mem_nil _⟩
  · obtain ⟨hBGO, hCFP, hEHP⟩ := hr
    apply CornerOblique.row2_false z hz
    simp only [CornerOblique.factors2, List.forall_mem_cons]
    exact ⟨
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hm _ ![0, 1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hOi 0), hBGO, (arcs.positiveArc 1 2 (by decide)).1, (arcs.positiveArc 2 3 (by decide)).1⟩),
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 3) (l := 4) (m := 7) (k := 9)
      (by apply min_sub hm _ ![0, 3, 4, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨sides.adp, (arcs.negativeArc 2 3 (by decide)).2, hEHP, (arcs.positiveArc 2 3 (by decide)).2⟩),
      (triangle_occupancyFactor_one_nonneg (i := 0) (j := 4) (l := 7) (k := 9)
      (by apply min_sub hm _ ![0, 4, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨diags.aep, hEHP, (arcs.positiveArc 2 3 (by decide)).2⟩),
      (quad_occupancyFactor_one_nonneg (i := 2) (j := 3) (l := 4) (m := 5) (k := 9)
      (by apply min_sub hm _ ![2, 3, 4, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 1 2 (by decide)).2, (arcs.negativeArc 2 3 (by decide)).2, (hPi 4), (show 0 < sarea (Q 5) (Q 2) (Q 9) from by have hs : sarea (Q 2) (Q 5) (Q 9) < 0 := hCFP; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (hAffine 0 (by decide)),
      (hAffine 1 (by decide)),
      (hAffine 10 (by decide)),
      (hAffine 11 (by decide)),
      (hAffine 12 (by decide)),
      (hAffine 13 (by decide)),
      (hAffine 14 (by decide)),
      (hAffine 15 (by decide)),
      (hAffine 16 (by decide)),
      (hAffine 17 (by decide)),
      (hAffine 18 (by decide)),
      (hAffine 19 (by decide)),
      (hAffine 2 (by decide)),
      (hAffine 20 (by decide)),
      (hAffine 21 (by decide)),
      (hAffine 22 (by decide)),
      (hAffine 23 (by decide)),
      (hAffine 24 (by decide)),
      (hAffine 25 (by decide)),
      (hAffine 26 (by decide)),
      (hAffine 27 (by decide)),
      (hAffine 28 (by decide)),
      (hAffine 29 (by decide)),
      (hAffine 3 (by decide)),
      (hAffine 30 (by decide)),
      (hAffine 31 (by decide)),
      (hAffine 32 (by decide)),
      (hAffine 33 (by decide)),
      (hAffine 34 (by decide)),
      (hAffine 35 (by decide)),
      hL36,
      hL37,
      (hAffine 4 (by decide)),
      (hAffine 5 (by decide)),
      (hAffine 6 (by decide)),
      (hAffine 7 (by decide)),
      (hAffine 8 (by decide)),
      (hAffine 9 (by decide)),
      (spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 1) (c₀ := 4) (d₀ := 5) (i := 1) (j := 5) true 6 hSprBF),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hm true ((hV 0 1 2 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hm true ((hOi 0)).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 0 3 4 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (diags.aep).le),
      (triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 8) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 0 1 (by decide)).1).le),
      (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true (hBGO).le),
      (triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 2 3 4 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 2 3 (by decide)).2).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 4)).le),
      (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm true (hEHP).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 8) (by decide) (by decide) (by decide) hm false (hAD).le),
      (triangleFactor_nonneg (i := 0) (j := 4) (l := 8) (by decide) (by decide) (by decide) hm false (diags.aeo).le),
      (triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false ((show sarea (Q 0) (Q 7) (Q 8) < 0 from by have hs : 0 < sarea (Q 7) (Q 0) (Q 8) := (arcs.positiveArc 2 3 (by decide)).1; unfold sarea at hs ⊢; linarith only [hs])).le),
      (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (hCFP).le),
      List.forall_mem_nil _⟩
  · obtain ⟨hBGO, hCFP, hEHP⟩ := hr
    apply CornerOblique.row3_false z hz
    simp only [CornerOblique.factors3, List.forall_mem_cons]
    exact ⟨
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 2) (m := 3) (k := 8)
      (by apply min_sub hm _ ![0, 1, 2, 3, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hOi 0), (arcs.negativeArc 0 1 (by decide)).1, (arcs.negativeArc 1 2 (by decide)).1, (show 0 < sarea (Q 3) (Q 0) (Q 8) from by have hs : sarea (Q 0) (Q 3) (Q 8) < 0 := hAD; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hm _ ![0, 1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hOi 0), hBGO, (arcs.positiveArc 1 2 (by decide)).1, (arcs.positiveArc 2 3 (by decide)).1⟩),
      (quad_occupancyFactor_one_nonneg (i := 2) (j := 3) (l := 4) (m := 5) (k := 9)
      (by apply min_sub hm _ ![2, 3, 4, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 1 2 (by decide)).2, (arcs.negativeArc 2 3 (by decide)).2, (hPi 4), (show 0 < sarea (Q 5) (Q 2) (Q 9) from by have hs : sarea (Q 2) (Q 5) (Q 9) < 0 := hCFP; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hm _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hPi 4), (arcs.positiveArc 0 1 (by decide)).2, (arcs.positiveArc 1 2 (by decide)).2, (show 0 < sarea (Q 7) (Q 4) (Q 9) from by have hs : sarea (Q 4) (Q 7) (Q 9) < 0 := hEHP; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (hAffine 0 (by decide)),
      (hAffine 1 (by decide)),
      (hAffine 10 (by decide)),
      (hAffine 11 (by decide)),
      (hAffine 12 (by decide)),
      (hAffine 13 (by decide)),
      (hAffine 14 (by decide)),
      (hAffine 15 (by decide)),
      (hAffine 16 (by decide)),
      (hAffine 18 (by decide)),
      (hAffine 2 (by decide)),
      (hAffine 21 (by decide)),
      (hAffine 23 (by decide)),
      (hAffine 24 (by decide)),
      (hAffine 25 (by decide)),
      (hAffine 26 (by decide)),
      (hAffine 27 (by decide)),
      (hAffine 28 (by decide)),
      (hAffine 29 (by decide)),
      (hAffine 3 (by decide)),
      (hAffine 30 (by decide)),
      (hAffine 31 (by decide)),
      (hAffine 32 (by decide)),
      (hAffine 33 (by decide)),
      (hAffine 34 (by decide)),
      (hAffine 35 (by decide)),
      hL36,
      hL37,
      (hAffine 4 (by decide)),
      (hAffine 5 (by decide)),
      (hAffine 6 (by decide)),
      (hAffine 7 (by decide)),
      (hAffine 8 (by decide)),
      (hAffine 9 (by decide)),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hm true ((hV 0 1 2 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hm true ((hOi 0)).le),
      (triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 8) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 0 1 (by decide)).1).le),
      (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true (hBGO).le),
      (triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 2 3 4 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 2 3 (by decide)).2).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 4)).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.positiveArc 0 1 (by decide)).2).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 8) (by decide) (by decide) (by decide) hm false (hAD).le),
      (triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false ((show sarea (Q 0) (Q 7) (Q 8) < 0 from by have hs : 0 < sarea (Q 7) (Q 0) (Q 8) := (arcs.positiveArc 2 3 (by decide)).1; unfold sarea at hs ⊢; linarith only [hs])).le),
      (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (hCFP).le),
      (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm false (hEHP).le),
      List.forall_mem_nil _⟩
  · obtain ⟨hBGO, hCFP, hEHP⟩ := hr
    apply CornerOblique.row4_false z hz
    simp only [CornerOblique.factors4, List.forall_mem_cons]
    exact ⟨
      (triangle_occupancyFactor_one_nonneg (i := 0) (j := 4) (l := 7) (k := 9)
      (by apply min_sub hm _ ![0, 4, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨diags.aep, hEHP, (arcs.positiveArc 2 3 (by decide)).2⟩),
      (quad_occupancyFactor_two_nonneg (i := 1) (j := 2) (l := 5) (m := 6) (k := 8) (n := 9)
      (by apply min_sub hm _ ![1, 2, 5, 6, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hV 1 2 5 (by decide) (by decide)), (hV 2 5 6 (by decide) (by decide)), (show 0 < sarea (Q 5) (Q 6) (Q 1) from by have hs : 0 < sarea (Q 1) (Q 5) (Q 6) := (hV 1 5 6 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs]), (show 0 < sarea (Q 6) (Q 1) (Q 2) from by have hs : 0 < sarea (Q 1) (Q 2) (Q 6) := (hV 1 2 6 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])⟩
      ⟨(arcs.negativeArc 0 1 (by decide)).1, sides.cfo, (arcs.positiveArc 0 1 (by decide)).1, (show 0 < sarea (Q 6) (Q 1) (Q 8) from by have hs : sarea (Q 1) (Q 6) (Q 8) < 0 := hBGO; unfold sarea at hs ⊢; linarith only [hs])⟩
      ⟨(arcs.negativeArc 0 1 (by decide)).2, hCFP, (arcs.positiveArc 0 1 (by decide)).2, (show 0 < sarea (Q 6) (Q 1) (Q 9) from by have hs : sarea (Q 1) (Q 6) (Q 9) < 0 := sides.bgp; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (triangle_occupancyFactor_one_nonneg (i := 1) (j := 2) (l := 5) (k := 9)
      (by apply min_sub hm _ ![1, 2, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 0 1 (by decide)).2, hCFP, (show 0 < sarea (Q 5) (Q 1) (Q 9) from by have hs : sarea (Q 1) (Q 5) (Q 9) < 0 := diags.bfp; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (triangle_occupancyFactor_one_nonneg (i := 1) (j := 5) (l := 6) (k := 8)
      (by apply min_sub hm _ ![1, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨diags.bfo, (arcs.positiveArc 0 1 (by decide)).1, (show 0 < sarea (Q 6) (Q 1) (Q 8) from by have hs : sarea (Q 1) (Q 6) (Q 8) < 0 := hBGO; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (hAffine 0 (by decide)),
      (hAffine 1 (by decide)),
      (hAffine 10 (by decide)),
      (hAffine 11 (by decide)),
      (hAffine 12 (by decide)),
      (hAffine 13 (by decide)),
      (hAffine 15 (by decide)),
      (hAffine 16 (by decide)),
      (hAffine 17 (by decide)),
      (hAffine 18 (by decide)),
      (hAffine 19 (by decide)),
      (hAffine 2 (by decide)),
      (hAffine 21 (by decide)),
      (hAffine 22 (by decide)),
      (hAffine 23 (by decide)),
      (hAffine 24 (by decide)),
      (hAffine 25 (by decide)),
      (hAffine 26 (by decide)),
      (hAffine 27 (by decide)),
      (hAffine 28 (by decide)),
      (hAffine 29 (by decide)),
      (hAffine 3 (by decide)),
      (hAffine 30 (by decide)),
      (hAffine 31 (by decide)),
      (hAffine 32 (by decide)),
      (hAffine 33 (by decide)),
      (hAffine 34 (by decide)),
      (hAffine 35 (by decide)),
      hL36,
      hL37,
      (hAffine 4 (by decide)),
      (hAffine 5 (by decide)),
      (hAffine 6 (by decide)),
      (hAffine 7 (by decide)),
      (hAffine 9 (by decide)),
      (spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 1) (c₀ := 4) (d₀ := 5) (i := 0) (j := 4) false 6 hSprAE),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hm true ((hOi 0)).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 0 3 4 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (diags.aep).le),
      (triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 0 (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 8) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 0 1 (by decide)).1).le),
      (triangleFactor_nonneg (i := 1) (j := 5) (l := 8) (by decide) (by decide) (by decide) hm true (diags.bfo).le),
      (triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 2 3 4 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true (hCFP).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 2 3 (by decide)).2).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 4)).le),
      (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm true (hEHP).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 5) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 5 (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 8) (by decide) (by decide) (by decide) hm false (hAD).le),
      (triangleFactor_nonneg (i := 1) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (diags.bfp).le),
      (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hBGO).le),
      (triangleFactor_nonneg (i := 1) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm false ((opNeg 1 (by decide))).le),
      (triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm false ((opNeg 4 (by decide))).le),
      List.forall_mem_nil _⟩
  · obtain ⟨hBGO, hCFP, hEHP⟩ := hr
    apply CornerOblique.row5_false z hz
    simp only [CornerOblique.factors5, List.forall_mem_cons]
    exact ⟨
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 2) (m := 3) (k := 8)
      (by apply min_sub hm _ ![0, 1, 2, 3, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hOi 0), (arcs.negativeArc 0 1 (by decide)).1, (arcs.negativeArc 1 2 (by decide)).1, (show 0 < sarea (Q 3) (Q 0) (Q 8) from by have hs : sarea (Q 0) (Q 3) (Q 8) < 0 := hAD; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (quad_occupancyFactor_two_nonneg (i := 1) (j := 2) (l := 5) (m := 6) (k := 8) (n := 9)
      (by apply min_sub hm _ ![1, 2, 5, 6, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hV 1 2 5 (by decide) (by decide)), (hV 2 5 6 (by decide) (by decide)), (show 0 < sarea (Q 5) (Q 6) (Q 1) from by have hs : 0 < sarea (Q 1) (Q 5) (Q 6) := (hV 1 5 6 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs]), (show 0 < sarea (Q 6) (Q 1) (Q 2) from by have hs : 0 < sarea (Q 1) (Q 2) (Q 6) := (hV 1 2 6 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])⟩
      ⟨(arcs.negativeArc 0 1 (by decide)).1, sides.cfo, (arcs.positiveArc 0 1 (by decide)).1, (show 0 < sarea (Q 6) (Q 1) (Q 8) from by have hs : sarea (Q 1) (Q 6) (Q 8) < 0 := hBGO; unfold sarea at hs ⊢; linarith only [hs])⟩
      ⟨(arcs.negativeArc 0 1 (by decide)).2, hCFP, (arcs.positiveArc 0 1 (by decide)).2, (show 0 < sarea (Q 6) (Q 1) (Q 9) from by have hs : sarea (Q 1) (Q 6) (Q 9) < 0 := sides.bgp; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (triangle_occupancyFactor_one_nonneg (i := 1) (j := 2) (l := 5) (k := 9)
      (by apply min_sub hm _ ![1, 2, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 0 1 (by decide)).2, hCFP, (show 0 < sarea (Q 5) (Q 1) (Q 9) from by have hs : sarea (Q 1) (Q 5) (Q 9) < 0 := diags.bfp; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (triangle_occupancyFactor_one_nonneg (i := 1) (j := 5) (l := 6) (k := 8)
      (by apply min_sub hm _ ![1, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨diags.bfo, (arcs.positiveArc 0 1 (by decide)).1, (show 0 < sarea (Q 6) (Q 1) (Q 8) from by have hs : sarea (Q 1) (Q 6) (Q 8) < 0 := hBGO; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hm _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hPi 4), (arcs.positiveArc 0 1 (by decide)).2, (arcs.positiveArc 1 2 (by decide)).2, (show 0 < sarea (Q 7) (Q 4) (Q 9) from by have hs : sarea (Q 4) (Q 7) (Q 9) < 0 := hEHP; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (hAffine 0 (by decide)),
      (hAffine 1 (by decide)),
      (hAffine 10 (by decide)),
      (hAffine 11 (by decide)),
      (hAffine 12 (by decide)),
      (hAffine 14 (by decide)),
      (hAffine 15 (by decide)),
      (hAffine 16 (by decide)),
      (hAffine 17 (by decide)),
      (hAffine 18 (by decide)),
      (hAffine 19 (by decide)),
      (hAffine 2 (by decide)),
      (hAffine 20 (by decide)),
      (hAffine 21 (by decide)),
      (hAffine 22 (by decide)),
      (hAffine 23 (by decide)),
      (hAffine 24 (by decide)),
      (hAffine 25 (by decide)),
      (hAffine 26 (by decide)),
      (hAffine 27 (by decide)),
      (hAffine 28 (by decide)),
      (hAffine 29 (by decide)),
      (hAffine 3 (by decide)),
      (hAffine 30 (by decide)),
      (hAffine 31 (by decide)),
      (hAffine 32 (by decide)),
      (hAffine 33 (by decide)),
      (hAffine 34 (by decide)),
      (hAffine 35 (by decide)),
      hL36,
      hL37,
      (hAffine 4 (by decide)),
      (hAffine 5 (by decide)),
      (hAffine 6 (by decide)),
      (hAffine 7 (by decide)),
      (hAffine 8 (by decide)),
      (hAffine 9 (by decide)),
      (spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 1) (c₀ := 4) (d₀ := 5) (i := 0) (j := 4) false 6 hSprAE),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hm true ((hOi 0)).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 0 3 4 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 3 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 0 (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 8) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 0 1 (by decide)).1).le),
      (triangleFactor_nonneg (i := 1) (j := 5) (l := 8) (by decide) (by decide) (by decide) hm true (diags.bfo).le),
      (triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 2 3 4 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true (hCFP).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 2 3 (by decide)).2).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 4)).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 5) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 5 (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 8) (by decide) (by decide) (by decide) hm false (hAD).le),
      (triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false ((show sarea (Q 0) (Q 7) (Q 8) < 0 from by have hs : 0 < sarea (Q 7) (Q 0) (Q 8) := (arcs.positiveArc 2 3 (by decide)).1; unfold sarea at hs ⊢; linarith only [hs])).le),
      (triangleFactor_nonneg (i := 1) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (diags.bfp).le),
      (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hBGO).le),
      (triangleFactor_nonneg (i := 1) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm false ((opNeg 1 (by decide))).le),
      (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm false (hEHP).le),
      (triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm false ((opNeg 4 (by decide))).le),
      List.forall_mem_nil _⟩
  · obtain ⟨hBGO, hCFP, hEHP⟩ := hr
    apply CornerOblique.row6_false z hz
    simp only [CornerOblique.factors6, List.forall_mem_cons]
    exact ⟨
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 3) (l := 4) (m := 7) (k := 9)
      (by apply min_sub hm _ ![0, 3, 4, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨sides.adp, (arcs.negativeArc 2 3 (by decide)).2, hEHP, (arcs.positiveArc 2 3 (by decide)).2⟩),
      (triangle_occupancyFactor_one_nonneg (i := 0) (j := 4) (l := 7) (k := 9)
      (by apply min_sub hm _ ![0, 4, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨diags.aep, hEHP, (arcs.positiveArc 2 3 (by decide)).2⟩),
      (quad_occupancyFactor_one_nonneg (i := 1) (j := 2) (l := 5) (m := 6) (k := 8)
      (by apply min_sub hm _ ![1, 2, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 0 1 (by decide)).1, sides.cfo, (arcs.positiveArc 0 1 (by decide)).1, (show 0 < sarea (Q 6) (Q 1) (Q 8) from by have hs : sarea (Q 1) (Q 6) (Q 8) < 0 := hBGO; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (triangle_occupancyFactor_one_nonneg (i := 1) (j := 5) (l := 6) (k := 8)
      (by apply min_sub hm _ ![1, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨diags.bfo, (arcs.positiveArc 0 1 (by decide)).1, (show 0 < sarea (Q 6) (Q 1) (Q 8) from by have hs : sarea (Q 1) (Q 6) (Q 8) < 0 := hBGO; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (quad_occupancyFactor_one_nonneg (i := 2) (j := 3) (l := 4) (m := 5) (k := 9)
      (by apply min_sub hm _ ![2, 3, 4, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 1 2 (by decide)).2, (arcs.negativeArc 2 3 (by decide)).2, (hPi 4), (show 0 < sarea (Q 5) (Q 2) (Q 9) from by have hs : sarea (Q 2) (Q 5) (Q 9) < 0 := hCFP; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (capFactor_nonneg (i := 2) (j := 3) (l := 6) hCap5.le),
      (capFactor_nonneg (i := 2) (j := 3) (l := 7) hCap0.le),
      (hAffine 0 (by decide)),
      (hAffine 1 (by decide)),
      (hAffine 10 (by decide)),
      (hAffine 11 (by decide)),
      (hAffine 12 (by decide)),
      (hAffine 15 (by decide)),
      (hAffine 16 (by decide)),
      (hAffine 17 (by decide)),
      (hAffine 18 (by decide)),
      (hAffine 19 (by decide)),
      (hAffine 2 (by decide)),
      (hAffine 20 (by decide)),
      (hAffine 21 (by decide)),
      (hAffine 22 (by decide)),
      (hAffine 23 (by decide)),
      (hAffine 24 (by decide)),
      (hAffine 25 (by decide)),
      (hAffine 26 (by decide)),
      (hAffine 27 (by decide)),
      (hAffine 28 (by decide)),
      (hAffine 29 (by decide)),
      (hAffine 3 (by decide)),
      (hAffine 30 (by decide)),
      (hAffine 31 (by decide)),
      (hAffine 32 (by decide)),
      (hAffine 33 (by decide)),
      (hAffine 34 (by decide)),
      (hAffine 35 (by decide)),
      hL36,
      hL37,
      (hAffine 4 (by decide)),
      (hAffine 5 (by decide)),
      (hAffine 6 (by decide)),
      (hAffine 7 (by decide)),
      (hAffine 8 (by decide)),
      (hAffine 9 (by decide)),
      (spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 1) (c₀ := 4) (d₀ := 5) (i := 0) (j := 4) false 6 hSprAE),
      (spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 1) (c₀ := 4) (d₀ := 5) (i := 1) (j := 5) true 6 hSprBF),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hm true ((hV 0 1 2 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (diags.aep).le),
      (triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 1 2 5 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 8) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 0 1 (by decide)).1).le),
      (triangleFactor_nonneg (i := 1) (j := 5) (l := 8) (by decide) (by decide) (by decide) hm true (diags.bfo).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 2 3 (by decide)).2).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 4)).le),
      (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm true (hEHP).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.positiveArc 0 1 (by decide)).2).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 8) (by decide) (by decide) (by decide) hm false (hAD).le),
      (triangleFactor_nonneg (i := 0) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false ((show sarea (Q 0) (Q 7) (Q 8) < 0 from by have hs : 0 < sarea (Q 7) (Q 0) (Q 8) := (arcs.positiveArc 2 3 (by decide)).1; unfold sarea at hs ⊢; linarith only [hs])).le),
      (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hBGO).le),
      (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (hCFP).le),
      List.forall_mem_nil _⟩
  · obtain ⟨hBGO, hCFP, hEHP⟩ := hr
    apply CornerOblique.row7_false z hz
    simp only [CornerOblique.factors7, List.forall_mem_cons]
    exact ⟨
      (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 2) (m := 3) (k := 8)
      (by apply min_sub hm _ ![0, 1, 2, 3, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hOi 0), (arcs.negativeArc 0 1 (by decide)).1, (arcs.negativeArc 1 2 (by decide)).1, (show 0 < sarea (Q 3) (Q 0) (Q 8) from by have hs : sarea (Q 0) (Q 3) (Q 8) < 0 := hAD; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (quad_occupancyFactor_one_nonneg (i := 1) (j := 2) (l := 5) (m := 6) (k := 8)
      (by apply min_sub hm _ ![1, 2, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(arcs.negativeArc 0 1 (by decide)).1, sides.cfo, (arcs.positiveArc 0 1 (by decide)).1, (show 0 < sarea (Q 6) (Q 1) (Q 8) from by have hs : sarea (Q 1) (Q 6) (Q 8) < 0 := hBGO; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (triangle_occupancyFactor_one_nonneg (i := 1) (j := 5) (l := 6) (k := 8)
      (by apply min_sub hm _ ![1, 5, 6, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨diags.bfo, (arcs.positiveArc 0 1 (by decide)).1, (show 0 < sarea (Q 6) (Q 1) (Q 8) from by have hs : sarea (Q 1) (Q 6) (Q 8) < 0 := hBGO; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (quad_occupancyFactor_one_nonneg (i := 4) (j := 5) (l := 6) (m := 7) (k := 9)
      (by apply min_sub hm _ ![4, 5, 6, 7, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hPi 4), (arcs.positiveArc 0 1 (by decide)).2, (arcs.positiveArc 1 2 (by decide)).2, (show 0 < sarea (Q 7) (Q 4) (Q 9) from by have hs : sarea (Q 4) (Q 7) (Q 9) < 0 := hEHP; unfold sarea at hs ⊢; linarith only [hs])⟩),
      (hAffine 0 (by decide)),
      (hAffine 1 (by decide)),
      (hAffine 10 (by decide)),
      (hAffine 11 (by decide)),
      (hAffine 12 (by decide)),
      (hAffine 13 (by decide)),
      (hAffine 14 (by decide)),
      (hAffine 15 (by decide)),
      (hAffine 16 (by decide)),
      (hAffine 17 (by decide)),
      (hAffine 18 (by decide)),
      (hAffine 19 (by decide)),
      (hAffine 2 (by decide)),
      (hAffine 20 (by decide)),
      (hAffine 21 (by decide)),
      (hAffine 23 (by decide)),
      (hAffine 24 (by decide)),
      (hAffine 25 (by decide)),
      (hAffine 26 (by decide)),
      (hAffine 27 (by decide)),
      (hAffine 28 (by decide)),
      (hAffine 29 (by decide)),
      (hAffine 3 (by decide)),
      (hAffine 30 (by decide)),
      (hAffine 31 (by decide)),
      (hAffine 32 (by decide)),
      (hAffine 33 (by decide)),
      (hAffine 34 (by decide)),
      (hAffine 35 (by decide)),
      hL36,
      hL37,
      (hAffine 4 (by decide)),
      (hAffine 5 (by decide)),
      (hAffine 6 (by decide)),
      (hAffine 7 (by decide)),
      (hAffine 8 (by decide)),
      (hAffine 9 (by decide)),
      (spreadFactor_nonneg_of_bound (a₀ := 0) (b₀ := 1) (c₀ := 4) (d₀ := 5) (i := 0) (j := 4) false 6 hSprAE),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hm true ((hOi 0)).le),
      (triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 1) (j := 2) (l := 8) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 0 1 (by decide)).1).le),
      (triangleFactor_nonneg (i := 1) (j := 5) (l := 8) (by decide) (by decide) (by decide) hm true (diags.bfo).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.negativeArc 2 3 (by decide)).2).le),
      (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 4)).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
      (triangleFactor_nonneg (i := 5) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm true ((arcs.positiveArc 0 1 (by decide)).2).le),
      (triangleFactor_nonneg (i := 0) (j := 3) (l := 8) (by decide) (by decide) (by decide) hm false (hAD).le),
      (triangleFactor_nonneg (i := 1) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (diags.bfp).le),
      (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hBGO).le),
      (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (hCFP).le),
      (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm false (hEHP).le),
      List.forall_mem_nil _⟩

/-- The sharp upper bound and equality classification in the entire
corner-edge four/four class. -/
theorem cornerFour_bound (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hw : lineWord V O P = LineClass.cornerFour.word) :
    minTriangleArea Q ≤ Astar ∧
      (minTriangleArea Q = Astar → Q = optimalConfiguration) := by
  by_cases hm : (93 / 2000 : ℝ) ≤ minTriangleArea Q
  · rcases cornerFour_obliqueSigns_or_failure hA hO hP hm hw with good | bad
    · exact cornerFour_sharp_of_obliqueSigns hA hO hP hm hw good
    · obtain ⟨a', b', c', d', e', f', g', h', O', P', hA', hO', hP', _, heq, hw', hsign⟩ := bad
      exact (cornerFour_ado_negative_false hA' hO' hP' (heq.symm ▸ hm) hw' hsign).elim
  · have hs := (lt_of_not_ge hm).trans threshold_lt_Astar
    exact ⟨hs.le, fun h => (hs.ne h).elim⟩

end Coordinates
end Heilbronn.Ten.EightBoundary.Tables
