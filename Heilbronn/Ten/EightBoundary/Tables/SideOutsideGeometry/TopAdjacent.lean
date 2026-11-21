module

public import Heilbronn.Ten.EightBoundary.Tables.SideOutsideGeometry.Support

/-! Geometric applications of the printed side-line outside rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables.SideOutside

open Cert Cert.Expr
open Heilbronn.Nine.RadialCatalogue (InPolygon)
open Heilbronn.Nine.QuadrilateralHull (quadArea)

section Coordinates

variable {a b c d e f g h : ℝ} {O P : Point}

local notation "Q" => eightConfig a b c d e f g h O P
local notation "V" => octagon a b c d e f g h
local notation "z" => unitCoordinates (literalCoordinates a b c d e f g h O P)

set_option maxHeartbeats 1000000 in
/-- The checked geometric application of the manuscript's row T1. -/
theorem T1_from_signs (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hm : 93 / 2000 ≤ minTriangleArea Q)
    (hw : lineWord V O P = LineClass.sideFour.word)
    (hAFO : 0 < sarea (Q 0) (Q 5) (Q 8))
    (hCHO : sarea (Q 2) (Q 7) (Q 8) < 0)
    (hDGP : sarea (Q 3) (Q 6) (Q 9) < 0)
    (hBHO : sarea (Q 1) (Q 7) (Q 8) < 0)
    (hAGO : 0 < sarea (Q 0) (Q 6) (Q 8)) : False := by
  have B := boundaryBounds_of_min hA hm
  have hz := unitCoordinates_mem (literalCoordinates_mem B hm hO.mem hP.mem)
  have hV := octagon_convex hA
  have hOi := eightConfig_first_inPolygon hA hO hm
  have hPi := eightConfig_second_inPolygon hA hP hm
  have L := sideLinePlacement hA hO hP hm hw
  have opPos (i : Fin 8) (hi : 4 ≤ i.val) : 0 < sarea (V i) O P := by
    rw [← sarea_cycle]
    exact sideFour_pos hw hi
  have opNeg (i : Fin 8) (hi : i.val < 4) : sarea (V i) O P < 0 := by
    rw [← sarea_cycle]
    exact sideFour_neg hm hw hi
  have hAffine (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg B hm hO.mem hP.mem hw i hi
  have hCapAEF := sarea_AEF_lt hA hm
  obtain ⟨hCap0, hCap1, hCap2, hCap3, hCap4, hCap5, hCap6⟩ := sarea_symmetry_caps hA hm
  have hAEO : 0 < sarea (Q 0) (Q 4) (Q 8) := by
    have hX : InTriangle (Q 8) (Q 0) (Q 5) (Q 7) := ⟨hAFO, (L.arcO 5 7 (by decide) (by decide)), (hOi 7)⟩
    have hs : 0 < sarea (Q 0) (Q 4) (Q 8) := positive_of_triangle hX
      (le_of_eq (sarea_self₁₃ _ _).symm) ((hV 0 4 5 (by decide) (by decide))).le ((hV 0 4 7 (by decide) (by decide))).le
      (point_edge_ne_zero hm (i := 0) (j := 4) (by decide)).1
    exact hs
  have hBGO : 0 < sarea (Q 1) (Q 6) (Q 8) := by
    have hX : InTriangle (Q 8) (Q 0) (Q 6) (Q 7) := ⟨hAGO, (L.arcO 6 7 (by decide) (by decide)), (hOi 7)⟩
    have hs : 0 < sarea (Q 1) (Q 6) (Q 8) := positive_of_triangle hX
      ((show 0 < sarea (Q 1) (Q 6) (Q 0) from by have hs : 0 < sarea (Q 0) (Q 1) (Q 6) := (hV 0 1 6 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])).le (le_of_eq (sarea_self₂₃ _ _).symm) ((hV 1 6 7 (by decide) (by decide))).le
      (point_edge_ne_zero hm (i := 1) (j := 6) (by decide)).1
    exact hs
  have hDHP : sarea (Q 3) (Q 7) (Q 9) < 0 := by
    have hX : InTriangle (Q 9) (Q 3) (Q 4) (Q 6) := ⟨(hPi 3), (L.arcP 4 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 3) (Q 9) from by have hs : sarea (Q 3) (Q 6) (Q 9) < 0 := hDGP; unfold sarea at hs ⊢; linarith only [hs])⟩
    have hs : 0 < sarea (Q 7) (Q 3) (Q 9) := positive_of_triangle hX
      (le_of_eq (sarea_self₂₃ _ _).symm) ((show 0 < sarea (Q 7) (Q 3) (Q 4) from by have hs : 0 < sarea (Q 3) (Q 4) (Q 7) := (hV 3 4 7 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])).le ((show 0 < sarea (Q 7) (Q 3) (Q 6) from by have hs : 0 < sarea (Q 3) (Q 6) (Q 7) := (hV 3 6 7 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])).le
      (point_edge_ne_zero hm (i := 7) (j := 3) (by decide)).2
    rw [sarea_swap₁₂ (Q 3) (Q 7) (Q 9)] at hs
    exact neg_pos.mp hs
  apply rowT1_false z hz
  simp only [factorsT1, List.forall_mem_cons]
  exact ⟨
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hm true ((hV 0 1 2 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 0 1 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 4) (l := 8) (by decide) (by decide) (by decide) hm true (hAEO).le),
    (triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (L.afp).le),
    (triangleFactor_nonneg (i := 0) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true (hAGO).le),
    (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true (hBGO).le),
    (triangleFactor_nonneg (i := 1) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false (hBHO).le),
    (triangleFactor_nonneg (i := 2) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 2 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 2) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false (hCHO).le),
    (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hm _ ![0, 1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(L.arcO 0 1 (by decide) (by decide)), hBGO, (L.arcO 6 7 (by decide) (by decide)), (hOi 7)⟩),
    (triangle_occupancyFactor_one_nonneg (i := 0) (j := 6) (l := 7) (k := 8)
      (by apply min_sub hm _ ![0, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨hAGO, (L.arcO 6 7 (by decide) (by decide)), (hOi 7)⟩),
    (quad_occupancyFactor_one_nonneg (i := 3) (j := 4) (l := 5) (m := 6) (k := 9)
      (by apply min_sub hm _ ![3, 4, 5, 6, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hPi 3), (L.arcP 4 5 (by decide) (by decide)), (L.arcP 5 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 3) (Q 9) from by have hs : sarea (Q 3) (Q 6) (Q 9) < 0 := hDGP; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 3)).le),
    (triangleFactor_nonneg (i := 3) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm false (hDGP).le),
    (triangleFactor_nonneg (i := 3) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm false (hDHP).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 4 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 4 (by decide))).le),
    (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 5) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 5 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 7) (j := 0) (l := 8) (by decide) (by decide) (by decide) hm true ((hOi 7)).le),
    (triangleFactor_nonneg (i := 7) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 7 (by decide))).le),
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
    (hAffine 36 (by decide)),
    (hAffine 37 (by decide)),
    (hAffine 38 (by decide)),
    (hAffine 39 (by decide)),
    (hAffine 4 (by decide)),
    (hAffine 5 (by decide)),
    (hAffine 6 (by decide)),
    (hAffine 7 (by decide)),
    (hAffine 8 (by decide)),
    (hAffine 9 (by decide)),
    List.forall_mem_nil _⟩

set_option maxHeartbeats 1000000 in
/-- The checked geometric application of the manuscript's row T2. -/
theorem T2_from_signs (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hm : 93 / 2000 ≤ minTriangleArea Q)
    (hw : lineWord V O P = LineClass.sideFour.word)
    (hAFO : 0 < sarea (Q 0) (Q 5) (Q 8))
    (hCHO : sarea (Q 2) (Q 7) (Q 8) < 0)
    (hDGP : sarea (Q 3) (Q 6) (Q 9) < 0)
    (_hBHO : sarea (Q 1) (Q 7) (Q 8) < 0)
    (hAGO : sarea (Q 0) (Q 6) (Q 8) < 0)
    (_hDFP : 0 < sarea (Q 3) (Q 5) (Q 9))
    (hBEP : 0 < sarea (Q 1) (Q 4) (Q 9))
    (hBGO : 0 < sarea (Q 1) (Q 6) (Q 8))
    (hCFP : 0 < sarea (Q 2) (Q 5) (Q 9)) : False := by
  have B := boundaryBounds_of_min hA hm
  have hz := unitCoordinates_mem (literalCoordinates_mem B hm hO.mem hP.mem)
  have hV := octagon_convex hA
  have hOi := eightConfig_first_inPolygon hA hO hm
  have hPi := eightConfig_second_inPolygon hA hP hm
  have L := sideLinePlacement hA hO hP hm hw
  have opPos (i : Fin 8) (hi : 4 ≤ i.val) : 0 < sarea (V i) O P := by
    rw [← sarea_cycle]
    exact sideFour_pos hw hi
  have opNeg (i : Fin 8) (hi : i.val < 4) : sarea (V i) O P < 0 := by
    rw [← sarea_cycle]
    exact sideFour_neg hm hw hi
  have hAffine (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg B hm hO.mem hP.mem hw i hi
  have hCapAEF := sarea_AEF_lt hA hm
  obtain ⟨hCap0, hCap1, hCap2, hCap3, hCap4, hCap5, hCap6⟩ := sarea_symmetry_caps hA hm
  apply rowT2_false z hz
  simp only [factorsT2, List.forall_mem_cons]
  exact ⟨
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hm true ((hV 0 1 2 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hm true (hAFO).le),
    (triangleFactor_nonneg (i := 0) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hAGO).le),
    (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 1) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (hBEP).le),
    (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true (hBGO).le),
    (triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 2 3 4 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true (hCFP).le),
    (triangleFactor_nonneg (i := 2) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false (hCHO).le),
    (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 3) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm false (hDGP).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 4 (by decide))).le),
    (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 7) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 7 (by decide))).le),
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
    (hAffine 36 (by decide)),
    (hAffine 37 (by decide)),
    (hAffine 38 (by decide)),
    (hAffine 39 (by decide)),
    (hAffine 4 (by decide)),
    (hAffine 5 (by decide)),
    (hAffine 6 (by decide)),
    (hAffine 7 (by decide)),
    (hAffine 8 (by decide)),
    (hAffine 9 (by decide)),
    List.forall_mem_nil _⟩

set_option maxHeartbeats 1000000 in
/-- The checked geometric application of the manuscript's row T3. -/
theorem T3_from_signs (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hm : 93 / 2000 ≤ minTriangleArea Q)
    (hw : lineWord V O P = LineClass.sideFour.word)
    (hAFO : 0 < sarea (Q 0) (Q 5) (Q 8))
    (hCHO : sarea (Q 2) (Q 7) (Q 8) < 0)
    (hDGP : sarea (Q 3) (Q 6) (Q 9) < 0)
    (hBHO : sarea (Q 1) (Q 7) (Q 8) < 0)
    (hAGO : sarea (Q 0) (Q 6) (Q 8) < 0)
    (hDFP : 0 < sarea (Q 3) (Q 5) (Q 9))
    (hBEP : 0 < sarea (Q 1) (Q 4) (Q 9))
    (hBGO : 0 < sarea (Q 1) (Q 6) (Q 8))
    (hCFP : sarea (Q 2) (Q 5) (Q 9) < 0) : False := by
  have B := boundaryBounds_of_min hA hm
  have hz := unitCoordinates_mem (literalCoordinates_mem B hm hO.mem hP.mem)
  have hV := octagon_convex hA
  have hOi := eightConfig_first_inPolygon hA hO hm
  have hPi := eightConfig_second_inPolygon hA hP hm
  have L := sideLinePlacement hA hO hP hm hw
  have opPos (i : Fin 8) (hi : 4 ≤ i.val) : 0 < sarea (V i) O P := by
    rw [← sarea_cycle]
    exact sideFour_pos hw hi
  have opNeg (i : Fin 8) (hi : i.val < 4) : sarea (V i) O P < 0 := by
    rw [← sarea_cycle]
    exact sideFour_neg hm hw hi
  have hAffine (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg B hm hO.mem hP.mem hw i hi
  have hCapAEF := sarea_AEF_lt hA hm
  obtain ⟨hCap0, hCap1, hCap2, hCap3, hCap4, hCap5, hCap6⟩ := sarea_symmetry_caps hA hm
  have hCEP : 0 < sarea (Q 2) (Q 4) (Q 9) := by
    have hX : InTriangle (Q 9) (Q 1) (Q 4) (Q 6) := ⟨hBEP, (L.arcP 4 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 1) (Q 9) from by have hs : sarea (Q 1) (Q 6) (Q 9) < 0 := L.bgp; unfold sarea at hs ⊢; linarith only [hs])⟩
    have hs : 0 < sarea (Q 2) (Q 4) (Q 9) := positive_of_triangle hX
      ((show 0 < sarea (Q 2) (Q 4) (Q 1) from by have hs : 0 < sarea (Q 1) (Q 2) (Q 4) := (hV 1 2 4 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])).le (le_of_eq (sarea_self₂₃ _ _).symm) ((hV 2 4 6 (by decide) (by decide))).le
      (point_edge_ne_zero hm (i := 2) (j := 4) (by decide)).2
    exact hs
  apply rowT3_false z hz
  simp only [factorsT3, List.forall_mem_cons]
  exact ⟨
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hm true ((hV 0 1 2 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hm true (hAFO).le),
    (triangleFactor_nonneg (i := 0) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hAGO).le),
    (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 1) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (hBEP).le),
    (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true (hBGO).le),
    (triangleFactor_nonneg (i := 1) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false (hBHO).le),
    (triangleFactor_nonneg (i := 2) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (hCEP).le),
    (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (hCFP).le),
    (triangleFactor_nonneg (i := 2) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false (hCHO).le),
    (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hm _ ![0, 1, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(L.arcO 0 1 (by decide) (by decide)), hBGO, (L.arcO 6 7 (by decide) (by decide)), (hOi 7)⟩),
    (quad_occupancyFactor_one_nonneg (i := 0) (j := 5) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hm _ ![0, 5, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨hAFO, (L.arcO 5 6 (by decide) (by decide)), (L.arcO 6 7 (by decide) (by decide)), (hOi 7)⟩),
    (quad_occupancyFactor_one_nonneg (i := 2) (j := 3) (l := 4) (m := 5) (k := 9)
      (by apply min_sub hm _ ![2, 3, 4, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(L.arcP 2 3 (by decide) (by decide)), (hPi 3), (L.arcP 4 5 (by decide) (by decide)), (show 0 < sarea (Q 5) (Q 2) (Q 9) from by have hs : sarea (Q 2) (Q 5) (Q 9) < 0 := hCFP; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (quad_occupancyFactor_one_nonneg (i := 3) (j := 4) (l := 5) (m := 6) (k := 9)
      (by apply min_sub hm _ ![3, 4, 5, 6, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(hPi 3), (L.arcP 4 5 (by decide) (by decide)), (L.arcP 5 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 3) (Q 9) from by have hs : sarea (Q 3) (Q 6) (Q 9) < 0 := hDGP; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 3)).le),
    (triangleFactor_nonneg (i := 3) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true (hDFP).le),
    (triangleFactor_nonneg (i := 3) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm false (hDGP).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 4 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 4 (by decide))).le),
    (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 7) (j := 0) (l := 8) (by decide) (by decide) (by decide) hm true ((hOi 7)).le),
    (triangleFactor_nonneg (i := 7) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 7 (by decide))).le),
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
    (hAffine 36 (by decide)),
    (hAffine 37 (by decide)),
    (hAffine 38 (by decide)),
    (hAffine 39 (by decide)),
    (hAffine 4 (by decide)),
    (hAffine 5 (by decide)),
    (hAffine 6 (by decide)),
    (hAffine 7 (by decide)),
    (hAffine 8 (by decide)),
    (hAffine 9 (by decide)),
    List.forall_mem_nil _⟩

set_option maxHeartbeats 1000000 in
/-- The checked geometric application of the manuscript's row T4. -/
theorem T4_from_signs (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hm : 93 / 2000 ≤ minTriangleArea Q)
    (hw : lineWord V O P = LineClass.sideFour.word)
    (hAFO : 0 < sarea (Q 0) (Q 5) (Q 8))
    (hCHO : sarea (Q 2) (Q 7) (Q 8) < 0)
    (hDGP : sarea (Q 3) (Q 6) (Q 9) < 0)
    (_hBHO : sarea (Q 1) (Q 7) (Q 8) < 0)
    (hAGO : sarea (Q 0) (Q 6) (Q 8) < 0)
    (_hDFP : 0 < sarea (Q 3) (Q 5) (Q 9))
    (hBEP : 0 < sarea (Q 1) (Q 4) (Q 9))
    (hBGO : sarea (Q 1) (Q 6) (Q 8) < 0)
    (hCFP : 0 < sarea (Q 2) (Q 5) (Q 9))
    (hAEP : 0 < sarea (Q 0) (Q 4) (Q 9)) : False := by
  have B := boundaryBounds_of_min hA hm
  have hz := unitCoordinates_mem (literalCoordinates_mem B hm hO.mem hP.mem)
  have hV := octagon_convex hA
  have hOi := eightConfig_first_inPolygon hA hO hm
  have hPi := eightConfig_second_inPolygon hA hP hm
  have L := sideLinePlacement hA hO hP hm hw
  have opPos (i : Fin 8) (hi : 4 ≤ i.val) : 0 < sarea (V i) O P := by
    rw [← sarea_cycle]
    exact sideFour_pos hw hi
  have opNeg (i : Fin 8) (hi : i.val < 4) : sarea (V i) O P < 0 := by
    rw [← sarea_cycle]
    exact sideFour_neg hm hw hi
  have hAffine (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg B hm hO.mem hP.mem hw i hi
  have hCapAEF := sarea_AEF_lt hA hm
  obtain ⟨hCap0, hCap1, hCap2, hCap3, hCap4, hCap5, hCap6⟩ := sarea_symmetry_caps hA hm
  have hAEO : 0 < sarea (Q 0) (Q 4) (Q 8) := hAEP.trans (L.chord_lt 0 4 (by decide) (by decide))
  have hDHP : sarea (Q 3) (Q 7) (Q 9) < 0 := by
    have hX : InTriangle (Q 9) (Q 3) (Q 4) (Q 6) := ⟨(hPi 3), (L.arcP 4 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 3) (Q 9) from by have hs : sarea (Q 3) (Q 6) (Q 9) < 0 := hDGP; unfold sarea at hs ⊢; linarith only [hs])⟩
    have hs : 0 < sarea (Q 7) (Q 3) (Q 9) := positive_of_triangle hX
      (le_of_eq (sarea_self₂₃ _ _).symm) ((show 0 < sarea (Q 7) (Q 3) (Q 4) from by have hs : 0 < sarea (Q 3) (Q 4) (Q 7) := (hV 3 4 7 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])).le ((show 0 < sarea (Q 7) (Q 3) (Q 6) from by have hs : 0 < sarea (Q 3) (Q 6) (Q 7) := (hV 3 6 7 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])).le
      (point_edge_ne_zero hm (i := 7) (j := 3) (by decide)).2
    rw [sarea_swap₁₂ (Q 3) (Q 7) (Q 9)] at hs
    exact neg_pos.mp hs
  apply rowT4_false z hz
  simp only [factorsT4, List.forall_mem_cons]
  exact ⟨
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hm true ((hV 0 1 2 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (hAEP).le),
    (triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hm true (hAFO).le),
    (triangleFactor_nonneg (i := 0) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm false (L.afp).le),
    (triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hAGO).le),
    (triangleFactor_nonneg (i := 0) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm false ((opNeg 0 (by decide))).le),
    (triangleFactor_nonneg (i := 1) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (hBEP).le),
    (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hBGO).le),
    (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true (hCFP).le),
    (triangleFactor_nonneg (i := 2) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false (hCHO).le),
    (triangle_occupancyFactor_one_nonneg (i := 0) (j := 4) (l := 5) (k := 9)
      (by apply min_sub hm _ ![0, 4, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨hAEP, (L.arcP 4 5 (by decide) (by decide)), (show 0 < sarea (Q 5) (Q 0) (Q 9) from by have hs : sarea (Q 0) (Q 5) (Q 9) < 0 := L.afp; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (triangle_occupancyFactor_two_nonneg (i := 0) (j := 4) (l := 6) (k := 8) (m := 9)
      (by apply min_sub hm _ ![0, 4, 6, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨hAEO, (L.arcO 4 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 0) (Q 8) from by have hs : sarea (Q 0) (Q 6) (Q 8) < 0 := hAGO; unfold sarea at hs ⊢; linarith only [hs])⟩
      ⟨hAEP, (L.arcP 4 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 0) (Q 9) from by have hs : sarea (Q 0) (Q 6) (Q 9) < 0 := L.agp; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (triangle_occupancyFactor_two_nonneg (i := 0) (j := 4) (l := 7) (k := 8) (m := 9)
      (by apply min_sub hm _ ![0, 4, 7, 8, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨hAEO, (L.arcO 4 7 (by decide) (by decide)), (hOi 7)⟩
      ⟨hAEP, (L.arcP 4 7 (by decide) (by decide)), (hPi 7)⟩),
    (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 3) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true ((hPi 3)).le),
    (triangleFactor_nonneg (i := 3) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true (L.dgo).le),
    (triangleFactor_nonneg (i := 3) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm false (hDGP).le),
    (triangleFactor_nonneg (i := 3) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm false (hDHP).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 4 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 4 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 4 (by decide))).le),
    (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 7) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 7 (by decide))).le),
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
    (hAffine 36 (by decide)),
    (hAffine 37 (by decide)),
    (hAffine 38 (by decide)),
    (hAffine 39 (by decide)),
    (hAffine 4 (by decide)),
    (hAffine 5 (by decide)),
    (hAffine 6 (by decide)),
    (hAffine 7 (by decide)),
    (hAffine 8 (by decide)),
    (hAffine 9 (by decide)),
    List.forall_mem_nil _⟩

set_option maxHeartbeats 1000000 in
/-- The checked geometric application of the manuscript's row T5. -/
theorem T5_from_signs (hA : EightAnchors a b c d e f g h)
    (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hm : 93 / 2000 ≤ minTriangleArea Q)
    (hw : lineWord V O P = LineClass.sideFour.word)
    (hAFO : 0 < sarea (Q 0) (Q 5) (Q 8))
    (hCHO : sarea (Q 2) (Q 7) (Q 8) < 0)
    (hDGP : sarea (Q 3) (Q 6) (Q 9) < 0)
    (_hBHO : sarea (Q 1) (Q 7) (Q 8) < 0)
    (hAGO : sarea (Q 0) (Q 6) (Q 8) < 0)
    (_hDFP : 0 < sarea (Q 3) (Q 5) (Q 9))
    (hBEP : 0 < sarea (Q 1) (Q 4) (Q 9))
    (hBGO : sarea (Q 1) (Q 6) (Q 8) < 0)
    (hCFP : 0 < sarea (Q 2) (Q 5) (Q 9))
    (hAEP : sarea (Q 0) (Q 4) (Q 9) < 0)
    (hDHO : 0 < sarea (Q 3) (Q 7) (Q 8)) : False := by
  have B := boundaryBounds_of_min hA hm
  have hz := unitCoordinates_mem (literalCoordinates_mem B hm hO.mem hP.mem)
  have hV := octagon_convex hA
  have hOi := eightConfig_first_inPolygon hA hO hm
  have hPi := eightConfig_second_inPolygon hA hP hm
  have L := sideLinePlacement hA hO hP hm hw
  have opPos (i : Fin 8) (hi : 4 ≤ i.val) : 0 < sarea (V i) O P := by
    rw [← sarea_cycle]
    exact sideFour_pos hw hi
  have opNeg (i : Fin 8) (hi : i.val < 4) : sarea (V i) O P < 0 := by
    rw [← sarea_cycle]
    exact sideFour_neg hm hw hi
  have hAffine (i : ℕ) (hi : i < 40) := sameSide_affineFactor_nonneg B hm hO.mem hP.mem hw i hi
  have hCapAEF := sarea_AEF_lt hA hm
  obtain ⟨hCap0, hCap1, hCap2, hCap3, hCap4, hCap5, hCap6⟩ := sarea_symmetry_caps hA hm
  have hAEO : 0 < sarea (Q 0) (Q 4) (Q 8) := by
    have hX : InTriangle (Q 8) (Q 0) (Q 5) (Q 6) := ⟨hAFO, (L.arcO 5 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 0) (Q 8) from by have hs : sarea (Q 0) (Q 6) (Q 8) < 0 := hAGO; unfold sarea at hs ⊢; linarith only [hs])⟩
    have hs : 0 < sarea (Q 0) (Q 4) (Q 8) := positive_of_triangle hX
      (le_of_eq (sarea_self₁₃ _ _).symm) ((hV 0 4 5 (by decide) (by decide))).le ((hV 0 4 6 (by decide) (by decide))).le
      (point_edge_ne_zero hm (i := 0) (j := 4) (by decide)).1
    exact hs
  have hDHP : sarea (Q 3) (Q 7) (Q 9) < 0 := by
    have hX : InTriangle (Q 9) (Q 3) (Q 4) (Q 6) := ⟨(hPi 3), (L.arcP 4 6 (by decide) (by decide)), (show 0 < sarea (Q 6) (Q 3) (Q 9) from by have hs : sarea (Q 3) (Q 6) (Q 9) < 0 := hDGP; unfold sarea at hs ⊢; linarith only [hs])⟩
    have hs : 0 < sarea (Q 7) (Q 3) (Q 9) := positive_of_triangle hX
      (le_of_eq (sarea_self₂₃ _ _).symm) ((show 0 < sarea (Q 7) (Q 3) (Q 4) from by have hs : 0 < sarea (Q 3) (Q 4) (Q 7) := (hV 3 4 7 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])).le ((show 0 < sarea (Q 7) (Q 3) (Q 6) from by have hs : 0 < sarea (Q 3) (Q 6) (Q 7) := (hV 3 6 7 (by decide) (by decide)); unfold sarea at hs ⊢; linarith only [hs])).le
      (point_edge_ne_zero hm (i := 7) (j := 3) (by decide)).2
    rw [sarea_swap₁₂ (Q 3) (Q 7) (Q 9)] at hs
    exact neg_pos.mp hs
  apply rowT5_false z hz
  simp only [factorsT5, List.forall_mem_cons]
  exact ⟨
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hm true ((hV 0 1 2 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 0 1 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 1 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 0 1 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 1) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 0 1 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 0) (j := 4) (l := 8) (by decide) (by decide) (by decide) hm true (hAEO).le),
    (triangleFactor_nonneg (i := 0) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm false (hAEP).le),
    (triangleFactor_nonneg (i := 0) (j := 5) (l := 8) (by decide) (by decide) (by decide) hm true (hAFO).le),
    (triangleFactor_nonneg (i := 0) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 0 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide) hm true ((hV 1 2 3 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 1) (j := 4) (l := 9) (by decide) (by decide) (by decide) hm true (hBEP).le),
    (triangleFactor_nonneg (i := 1) (j := 6) (l := 8) (by decide) (by decide) (by decide) hm false (hBGO).le),
    (triangleFactor_nonneg (i := 2) (j := 3) (l := 4) (by decide) (by decide) (by decide) hm true ((hV 2 3 4 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 2) (j := 3) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 2 3 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 2) (j := 3) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 2 3 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 2) (j := 3) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 2 3 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 2) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true (hCFP).le),
    (triangleFactor_nonneg (i := 2) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm false (hCHO).le),
    (quad_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 4) (m := 5) (k := 9)
      (by apply min_sub hm _ ![0, 1, 4, 5, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(L.arcP 0 1 (by decide) (by decide)), hBEP, (L.arcP 4 5 (by decide) (by decide)), (show 0 < sarea (Q 5) (Q 0) (Q 9) from by have hs : sarea (Q 0) (Q 5) (Q 9) < 0 := L.afp; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (triangle_occupancyFactor_one_nonneg (i := 0) (j := 1) (l := 4) (k := 9)
      (by apply min_sub hm _ ![0, 1, 4, 9] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(L.arcP 0 1 (by decide) (by decide)), hBEP, (show 0 < sarea (Q 4) (Q 0) (Q 9) from by have hs : sarea (Q 0) (Q 4) (Q 9) < 0 := hAEP; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (quad_occupancyFactor_one_nonneg (i := 2) (j := 3) (l := 6) (m := 7) (k := 8)
      (by apply min_sub hm _ ![2, 3, 6, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(L.arcO 2 3 (by decide) (by decide)), L.dgo, (L.arcO 6 7 (by decide) (by decide)), (show 0 < sarea (Q 7) (Q 2) (Q 8) from by have hs : sarea (Q 2) (Q 7) (Q 8) < 0 := hCHO; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (triangle_occupancyFactor_one_nonneg (i := 2) (j := 3) (l := 7) (k := 8)
      (by apply min_sub hm _ ![2, 3, 7, 8] (by decide) (by decide); intro i; fin_cases i <;> rfl)
      ⟨(L.arcO 2 3 (by decide) (by decide)), hDHO, (show 0 < sarea (Q 7) (Q 2) (Q 8) from by have hs : sarea (Q 2) (Q 7) (Q 8) < 0 := hCHO; unfold sarea at hs ⊢; linarith only [hs])⟩),
    (triangleFactor_nonneg (i := 3) (j := 4) (l := 5) (by decide) (by decide) (by decide) hm true ((hV 3 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 3) (j := 6) (l := 9) (by decide) (by decide) (by decide) hm false (hDGP).le),
    (triangleFactor_nonneg (i := 3) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true (hDHO).le),
    (triangleFactor_nonneg (i := 3) (j := 7) (l := 9) (by decide) (by decide) (by decide) hm false (hDHP).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 6) (by decide) (by decide) (by decide) hm true ((hV 4 5 6 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 5) (l := 9) (by decide) (by decide) (by decide) hm true ((L.arcP 4 5 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 4) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 4 (by decide))).le),
    (triangleFactor_nonneg (i := 5) (j := 6) (l := 7) (by decide) (by decide) (by decide) hm true ((hV 5 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 6) (j := 7) (l := 8) (by decide) (by decide) (by decide) hm true ((L.arcO 6 7 (by decide) (by decide))).le),
    (triangleFactor_nonneg (i := 7) (j := 8) (l := 9) (by decide) (by decide) (by decide) hm true ((opPos 7 (by decide))).le),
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
    (hAffine 36 (by decide)),
    (hAffine 37 (by decide)),
    (hAffine 38 (by decide)),
    (hAffine 39 (by decide)),
    (hAffine 4 (by decide)),
    (hAffine 5 (by decide)),
    (hAffine 6 (by decide)),
    (hAffine 7 (by decide)),
    (hAffine 8 (by decide)),
    (hAffine 9 (by decide)),
    List.forall_mem_nil _⟩

end Coordinates
end Heilbronn.Ten.EightBoundary.Tables.SideOutside
