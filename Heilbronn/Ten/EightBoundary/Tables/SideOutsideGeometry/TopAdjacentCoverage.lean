module

public import Heilbronn.Ten.EightBoundary.Tables.SideOutsideGeometry.TopAdjacent
public import Heilbronn.Ten.EightBoundary.SideContainedPlacement

/-!
# The five top-adjacent rows cover the placement

Vertical reflection and interchange of the two interior points preserve the
top-adjacent placement. They give exactly the paired sign changes used in
the case tree in N8_SIDE_OUTSIDE.md, §2.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables.SideOutside

open Heilbronn.Nine.RadialCatalogue

/-- All five top-adjacent sign alternatives contradict the area threshold. -/
theorem topAdjacent_excluded {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hw : lineWord (octagon a b c d e f g h) O P = LineClass.sideFour.word)
    (hAFO : 0 < sarea (0, a) (f, 1) O)
    (hCHO : sarea (c, 0) (0, h) O < 0)
    (hDGP : sarea (1, d) (g, 1) P < 0)
    (hBEP : 0 < sarea (b, 0) (1, e) P)
    (hBHO : sarea (b, 0) (0, h) O < 0) : False := by
  let V := octagon a b c d e f g h
  obtain ⟨a', b', c', d', e', f', g', h', hA', hO', hP', hm', hw', hv⟩ :=
    sideFour_reorient true true 1 (by funext i; fin_cases i <;> decide) hA hO hP hm hw
  let O' := (symOf true 1).apply P
  let P' := (symOf true 1).apply O
  let V' := octagon a' b' c' d' e' f' g' h'
  have sO (i j : Fin 8) : sarea (V' i) (V' j) O' =
      -sarea (V (labelPerm true 1 i)) (V (labelPerm true 1 j)) P := by
    dsimp only [V', O']
    rw [hv i, hv j, symOf_sarea]
    simp [V]
  have sP (i j : Fin 8) : sarea (V' i) (V' j) P' =
      -sarea (V (labelPerm true 1 i)) (V (labelPerm true 1 j)) O := by
    dsimp only [V', P']
    rw [hv i, hv j, symOf_sarea]
    simp [V]
  have hAFO' : 0 < sarea (V' 0) (V' 5) O' := by
    rw [sO]
    exact neg_pos.mpr hDGP
  have hCHO' : sarea (V' 2) (V' 7) O' < 0 := by
    rw [sO]
    exact neg_neg_of_pos hBEP
  have hDGP' : sarea (V' 3) (V' 6) P' < 0 := by
    rw [sP]
    exact neg_neg_of_pos hAFO
  have hBEP' : 0 < sarea (V' 1) (V' 4) P' := by
    rw [sP]
    exact neg_pos.mpr hCHO
  have hBHO' : sarea (V' 1) (V' 7) O' < 0 := by
    rcases lt_or_gt_of_ne (point_edge_ne_zero hm' (i := 1) (j := 7) (by decide)).1 with h | h
    · exact h
    · exact ((above_CH_DH_of_BHO hA' hO' hm' h).2.1.not_gt hCHO').elim
  rcases lt_or_gt_of_ne (point_edge_ne_zero hm (i := 0) (j := 6) (by decide)).1 with hago | hago
  · rcases lt_or_gt_of_ne (point_edge_ne_zero hm (i := 3) (j := 5) (by decide)).2 with hdfp | hdfp
    · have hago' : 0 < sarea (V' 0) (V' 6) O' := by
        rw [sO]
        exact neg_pos.mpr hdfp
      exact T1_from_signs hA' hO' hP' hm' hw' hAFO' hCHO' hDGP' hBHO' hago'
    · have hago' : sarea (V' 0) (V' 6) O' < 0 := by
        rw [sO]
        exact neg_neg_of_pos hdfp
      have hdfp' : 0 < sarea (V' 3) (V' 5) P' := by
        rw [sP]
        exact neg_pos.mpr hago
      rcases lt_or_gt_of_ne (point_edge_ne_zero hm (i := 1) (j := 6) (by decide)).1 with hbgo | hbgo
      · have hcfp' : 0 < sarea (V' 2) (V' 5) P' := by
          rw [sP]
          exact neg_pos.mpr hbgo
        rcases lt_or_gt_of_ne (point_edge_ne_zero hm (i := 2) (j := 5) (by decide)).2 with hcfp | hcfp
        · have hbgo' : 0 < sarea (V' 1) (V' 6) O' := by
            rw [sO]
            exact neg_pos.mpr hcfp
          exact T2_from_signs hA' hO' hP' hm' hw' hAFO' hCHO' hDGP' hBHO' hago' hdfp'
            hBEP' hbgo' hcfp'
        · have hbgo' : sarea (V' 1) (V' 6) O' < 0 := by
            rw [sO]
            exact neg_neg_of_pos hcfp
          rcases lt_or_gt_of_ne (point_edge_ne_zero hm (i := 0) (j := 4) (by decide)).2 with haep | haep
          · rcases lt_or_gt_of_ne (point_edge_ne_zero hm (i := 3) (j := 7) (by decide)).1 with hdho | hdho
            · have haep' : 0 < sarea (V' 0) (V' 4) P' := by
                rw [sP]
                exact neg_pos.mpr hdho
              exact T4_from_signs hA' hO' hP' hm' hw' hAFO' hCHO' hDGP' hBHO' hago'
                hdfp' hBEP' hbgo' hcfp' haep'
            · exact T5_from_signs hA hO hP hm hw hAFO hCHO hDGP hBHO hago hdfp hBEP
                hbgo hcfp haep hdho
          · exact T4_from_signs hA hO hP hm hw hAFO hCHO hDGP hBHO hago hdfp hBEP hbgo hcfp haep
      · rcases lt_or_gt_of_ne (point_edge_ne_zero hm (i := 2) (j := 5) (by decide)).2 with hcfp | hcfp
        · exact T3_from_signs hA hO hP hm hw hAFO hCHO hDGP hBHO hago hdfp hBEP hbgo hcfp
        · exact T2_from_signs hA hO hP hm hw hAFO hCHO hDGP hBHO hago hdfp hBEP hbgo hcfp
  · exact T1_from_signs hA hO hP hm hw hAFO hCHO hDGP hBHO hago

end Heilbronn.Ten.EightBoundary.Tables.SideOutside
