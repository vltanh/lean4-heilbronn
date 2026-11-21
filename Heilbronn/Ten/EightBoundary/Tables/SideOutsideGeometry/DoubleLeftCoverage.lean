module

public import Heilbronn.Ten.EightBoundary.Tables.SideOutsideGeometry.DoubleLeft

/-!
# Symmetry coverage of the eight double-left rows

Horizontal reflection keeps the same-side representative word. It
interchanges the paired signs used in the successive splits of
`n10/hand/N8_SIDE_OUTSIDE.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables.SideOutside

open Heilbronn.Nine.RadialCatalogue (symOf symOf_sarea labelPerm)

private theorem horizontal_word :
    lineWordAct true false 3 LineClass.sideFour.word = LineClass.sideFour.word := by
  funext i
  fin_cases i <;> rfl

/-- Eight checked rows cover the double-left placement. -/
theorem doubleLeft_excluded {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h) (hO : InOpenSquare O) (hP : InOpenSquare P)
    (hm : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hw : lineWord (octagon a b c d e f g h) O P = LineClass.sideFour.word)
    (hafo : 0 < sarea (0, a) (f, 1) O) (hcho : 0 < sarea (c, 0) (0, h) O) : False := by
  let Q := eightConfig a b c d e f g h O P
  let V := octagon a b c d e f g h
  have hs : 0 < minTriangleArea Q := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
  obtain ⟨a', b', c', d', e', f', g', h', hA', hO', hP', hm', hw', hV'⟩ :=
    sideFour_reorient true false 3 horizontal_word hA hO hP hm hw
  let S := (symOf true 3).apply
  let V' := octagon a' b' c' d' e' f' g' h'
  let Q' := eightConfig a' b' c' d' e' f' g' h' (S O) (S P)
  have moved (i j : Fin 8) (X : Point) :
      sarea (V' i) (V' j) (S X) =
        -sarea (V (labelPerm true 3 i)) (V (labelPerm true 3 j)) X := by
    change sarea (octagon a' b' c' d' e' f' g' h' i)
      (octagon a' b' c' d' e' f' g' h' j) (S X) = _
    rw [hV' i, hV' j, symOf_sarea]
    simp [V]
  have mAFO : sarea (Q' 0) (Q' 5) (Q' 8) = sarea (Q 2) (Q 7) (Q 8) := by
    change sarea (V' 0) (V' 5) (S O) = _
    rw [moved]
    change -sarea (Q 7) (Q 2) (Q 8) = _
    rw [sarea_swap₁₂ (Q 2) (Q 7) (Q 8), neg_neg]
  have mCHO : sarea (Q' 2) (Q' 7) (Q' 8) = sarea (Q 0) (Q 5) (Q 8) := by
    change sarea (V' 2) (V' 7) (S O) = _
    rw [moved]
    change -sarea (Q 5) (Q 0) (Q 8) = _
    rw [sarea_swap₁₂ (Q 0) (Q 5) (Q 8), neg_neg]
  have mBHO : sarea (Q' 1) (Q' 7) (Q' 8) = sarea (Q 0) (Q 6) (Q 8) := by
    change sarea (V' 1) (V' 7) (S O) = _
    rw [moved]
    change -sarea (Q 6) (Q 0) (Q 8) = _
    rw [sarea_swap₁₂ (Q 0) (Q 6) (Q 8), neg_neg]
  have mAGO : sarea (Q' 0) (Q' 6) (Q' 8) = sarea (Q 1) (Q 7) (Q 8) := by
    change sarea (V' 0) (V' 6) (S O) = _
    rw [moved]
    change -sarea (Q 7) (Q 1) (Q 8) = _
    rw [sarea_swap₁₂ (Q 1) (Q 7) (Q 8), neg_neg]
  have mBGO : sarea (Q' 1) (Q' 6) (Q' 8) = sarea (Q 1) (Q 6) (Q 8) := by
    change sarea (V' 1) (V' 6) (S O) = _
    rw [moved]
    change -sarea (Q 6) (Q 1) (Q 8) = _
    rw [sarea_swap₁₂ (Q 1) (Q 6) (Q 8), neg_neg]
  have mCFP : sarea (Q' 2) (Q' 5) (Q' 9) = sarea (Q 2) (Q 5) (Q 9) := by
    change sarea (V' 2) (V' 5) (S P) = _
    rw [moved]
    change -sarea (Q 5) (Q 2) (Q 9) = _
    rw [sarea_swap₁₂ (Q 2) (Q 5) (Q 9), neg_neg]
  have mAEP : sarea (Q' 0) (Q' 4) (Q' 9) = sarea (Q 3) (Q 7) (Q 9) := by
    change sarea (V' 0) (V' 4) (S P) = _
    rw [moved]
    change -sarea (Q 7) (Q 3) (Q 9) = _
    rw [sarea_swap₁₂ (Q 3) (Q 7) (Q 9), neg_neg]
  have mDHP : sarea (Q' 3) (Q' 7) (Q' 9) = sarea (Q 0) (Q 4) (Q 9) := by
    change sarea (V' 3) (V' 7) (S P) = _
    rw [moved]
    change -sarea (Q 4) (Q 0) (Q 9) = _
    rw [sarea_swap₁₂ (Q 0) (Q 4) (Q 9), neg_neg]
  have mBFP : sarea (Q' 1) (Q' 5) (Q' 9) = sarea (Q 2) (Q 6) (Q 9) := by
    change sarea (V' 1) (V' 5) (S P) = _
    rw [moved]
    change -sarea (Q 6) (Q 2) (Q 9) = _
    rw [sarea_swap₁₂ (Q 2) (Q 6) (Q 9), neg_neg]
  have mCGP : sarea (Q' 2) (Q' 6) (Q' 9) = sarea (Q 1) (Q 5) (Q 9) := by
    change sarea (V' 2) (V' 6) (S P) = _
    rw [moved]
    change -sarea (Q 5) (Q 1) (Q 9) = _
    rw [sarea_swap₁₂ (Q 1) (Q 5) (Q 9), neg_neg]
  have mBEP : sarea (Q' 1) (Q' 4) (Q' 9) = sarea (Q 3) (Q 6) (Q 9) := by
    change sarea (V' 1) (V' 4) (S P) = _
    rw [moved]
    change -sarea (Q 6) (Q 3) (Q 9) = _
    rw [sarea_swap₁₂ (Q 3) (Q 6) (Q 9), neg_neg]
  have mDGP : sarea (Q' 3) (Q' 6) (Q' 9) = sarea (Q 1) (Q 4) (Q 9) := by
    change sarea (V' 3) (V' 6) (S P) = _
    rw [moved]
    change -sarea (Q 4) (Q 1) (Q 9) = _
    rw [sarea_swap₁₂ (Q 1) (Q 4) (Q 9), neg_neg]
  by_cases pBHO : 0 < sarea (Q 1) (Q 7) (Q 8)
  · exact D1_from_signs hA hO hP hm hw hafo hcho pBHO
  have nBHO := lt_of_le_of_ne (le_of_not_gt pBHO) (sarea_ne_zero_of_min_pos hs 1 7 8)
  by_cases pAGO : 0 < sarea (Q 0) (Q 6) (Q 8)
  · exact D1_from_signs hA' hO' hP' hm' hw'
        (by change 0 < sarea (Q' 0) (Q' 5) (Q' 8); rw [mAFO]; exact hcho)
        (by change 0 < sarea (Q' 2) (Q' 7) (Q' 8); rw [mCHO]; exact hafo)
        (by change 0 < sarea (Q' 1) (Q' 7) (Q' 8); rw [mBHO]; exact pAGO)
  have nAGO := lt_of_le_of_ne (le_of_not_gt pAGO) (sarea_ne_zero_of_min_pos hs 0 6 8)
  by_cases pBGO : 0 < sarea (Q 1) (Q 6) (Q 8)
  · exact D2_from_signs hA hO hP hm hw hafo hcho nBHO nAGO pBGO
  have nBGO := lt_of_le_of_ne (le_of_not_gt pBGO) (sarea_ne_zero_of_min_pos hs 1 6 8)
  by_cases pCFP : 0 < sarea (Q 2) (Q 5) (Q 9)
  · by_cases pAEP : 0 < sarea (Q 0) (Q 4) (Q 9)
    · exact D4_from_signs hA hO hP hm hw hafo hcho nBHO nAGO nBGO pCFP pAEP
    have nAEP := lt_of_le_of_ne (le_of_not_gt pAEP) (sarea_ne_zero_of_min_pos hs 0 4 9)
    by_cases pDHP : 0 < sarea (Q 3) (Q 7) (Q 9)
    · exact D4_from_signs hA' hO' hP' hm' hw'
        (by change 0 < sarea (Q' 0) (Q' 5) (Q' 8); rw [mAFO]; exact hcho)
        (by change 0 < sarea (Q' 2) (Q' 7) (Q' 8); rw [mCHO]; exact hafo)
        (by change sarea (Q' 1) (Q' 7) (Q' 8) < 0; rw [mBHO]; exact nAGO)
        (by change sarea (Q' 0) (Q' 6) (Q' 8) < 0; rw [mAGO]; exact nBHO)
        (by change sarea (Q' 1) (Q' 6) (Q' 8) < 0; rw [mBGO]; exact nBGO)
        (by change 0 < sarea (Q' 2) (Q' 5) (Q' 9); rw [mCFP]; exact pCFP)
        (by change 0 < sarea (Q' 0) (Q' 4) (Q' 9); rw [mAEP]; exact pDHP)
    have nDHP := lt_of_le_of_ne (le_of_not_gt pDHP) (sarea_ne_zero_of_min_pos hs 3 7 9)
    by_cases pBFP : 0 < sarea (Q 1) (Q 5) (Q 9)
    · exact D5_from_signs hA hO hP hm hw hafo hcho nBHO nAGO nBGO pCFP nAEP nDHP pBFP
    have nBFP := lt_of_le_of_ne (le_of_not_gt pBFP) (sarea_ne_zero_of_min_pos hs 1 5 9)
    by_cases pCGP : 0 < sarea (Q 2) (Q 6) (Q 9)
    · exact D5_from_signs hA' hO' hP' hm' hw'
        (by change 0 < sarea (Q' 0) (Q' 5) (Q' 8); rw [mAFO]; exact hcho)
        (by change 0 < sarea (Q' 2) (Q' 7) (Q' 8); rw [mCHO]; exact hafo)
        (by change sarea (Q' 1) (Q' 7) (Q' 8) < 0; rw [mBHO]; exact nAGO)
        (by change sarea (Q' 0) (Q' 6) (Q' 8) < 0; rw [mAGO]; exact nBHO)
        (by change sarea (Q' 1) (Q' 6) (Q' 8) < 0; rw [mBGO]; exact nBGO)
        (by change 0 < sarea (Q' 2) (Q' 5) (Q' 9); rw [mCFP]; exact pCFP)
        (by change sarea (Q' 0) (Q' 4) (Q' 9) < 0; rw [mAEP]; exact nDHP)
        (by change sarea (Q' 3) (Q' 7) (Q' 9) < 0; rw [mDHP]; exact nAEP)
        (by change 0 < sarea (Q' 1) (Q' 5) (Q' 9); rw [mBFP]; exact pCGP)
    have nCGP := lt_of_le_of_ne (le_of_not_gt pCGP) (sarea_ne_zero_of_min_pos hs 2 6 9)
    by_cases pBEP : 0 < sarea (Q 1) (Q 4) (Q 9)
    · by_cases pDGP : 0 < sarea (Q 3) (Q 6) (Q 9)
      · exact D6_from_signs hA hO hP hm hw hafo hcho nBHO nAGO nBGO pCFP nAEP nDHP nBFP nCGP pBEP pDGP
      have nDGP := lt_of_le_of_ne (le_of_not_gt pDGP) (sarea_ne_zero_of_min_pos hs 3 6 9)
      exact D7_from_signs hA hO hP hm hw hafo hcho nBHO nAGO nBGO pCFP nAEP nDHP nBFP nCGP nDGP pBEP
    have nBEP := lt_of_le_of_ne (le_of_not_gt pBEP) (sarea_ne_zero_of_min_pos hs 1 4 9)
    by_cases pDGP : 0 < sarea (Q 3) (Q 6) (Q 9)
    · exact D7_from_signs hA' hO' hP' hm' hw'
        (by change 0 < sarea (Q' 0) (Q' 5) (Q' 8); rw [mAFO]; exact hcho)
        (by change 0 < sarea (Q' 2) (Q' 7) (Q' 8); rw [mCHO]; exact hafo)
        (by change sarea (Q' 1) (Q' 7) (Q' 8) < 0; rw [mBHO]; exact nAGO)
        (by change sarea (Q' 0) (Q' 6) (Q' 8) < 0; rw [mAGO]; exact nBHO)
        (by change sarea (Q' 1) (Q' 6) (Q' 8) < 0; rw [mBGO]; exact nBGO)
        (by change 0 < sarea (Q' 2) (Q' 5) (Q' 9); rw [mCFP]; exact pCFP)
        (by change sarea (Q' 0) (Q' 4) (Q' 9) < 0; rw [mAEP]; exact nDHP)
        (by change sarea (Q' 3) (Q' 7) (Q' 9) < 0; rw [mDHP]; exact nAEP)
        (by change sarea (Q' 1) (Q' 5) (Q' 9) < 0; rw [mBFP]; exact nCGP)
        (by change sarea (Q' 2) (Q' 6) (Q' 9) < 0; rw [mCGP]; exact nBFP)
        (by change sarea (Q' 3) (Q' 6) (Q' 9) < 0; rw [mDGP]; exact nBEP)
        (by change 0 < sarea (Q' 1) (Q' 4) (Q' 9); rw [mBEP]; exact pDGP)
    have nDGP := lt_of_le_of_ne (le_of_not_gt pDGP) (sarea_ne_zero_of_min_pos hs 3 6 9)
    exact D8_from_signs hA hO hP hm hw hafo hcho nBHO nAGO nBGO pCFP nAEP nDHP nBFP nCGP nDGP nBEP
  have nCFP := lt_of_le_of_ne (le_of_not_gt pCFP) (sarea_ne_zero_of_min_pos hs 2 5 9)
  exact D3_from_signs hA hO hP hm hw hafo hcho nBHO nAGO nBGO nCFP

end Heilbronn.Ten.EightBoundary.Tables.SideOutside
