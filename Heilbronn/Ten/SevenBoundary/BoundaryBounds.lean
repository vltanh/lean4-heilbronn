module

public import Heilbronn.Ten.SevenBoundary.Setting

/-!
# The seven-contact rational box

Section 4 of `n10/hand/N7_PLACEMENTS.md`. The bottom span satisfies
one quadratic inequality. Its two rational brackets then give the
pointwise bounds for both vertical sides, the top contact, and the
three interior points.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary

/-- The rational anchor bounds with one contact on the top side. -/
structure BoundaryBounds (a h b c d e f : ℝ) : Prop where
  anchors : SevenAnchors a h b c d e f
  bottomLower : 117 / 1000 < c - b
  bottomUpper : c - b < 79 / 100
  leftLower : 93 / 790 < a
  rightLower : 93 / 790 < d
  leftSpan : h - a < 697 / 790
  rightSpan : e - d < 697 / 790
  lowerLeft : 7347 / 69700 < b
  lowerRight : 7347 / 69700 < 1 - c
  topLeft : 7347 / 69700 < f
  topRight : f < 1 - 7347 / 69700

/-- The four bottom and lower-side ears prove the complete anchor box. -/
theorem boundaryBounds_of_min {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z)) :
    BoundaryBounds a h b c d e f := by
  have hA' := hA
  obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hbf, hfc⟩, _, _⟩ := hA'
  let M := c - b
  let L := h - a
  let R := e - d
  let s : ℝ := 93 / 1000
  have hM : 0 < M := sub_pos.mpr hbc
  have hL : 0 < L := sub_pos.mpr hah
  have hR : 0 < R := sub_pos.mpr hde
  have hABC : s ≤ a * M := by
    have area  := two_le_abs (area_of_le_min hmin 0 2 3)
    change 2 * (93 / 2000) ≤ |sarea (0,a) (b,0) (c,0)| at area
    rw [show sarea (0,a) (b,0) (c,0) = a * M by unfold sarea M; ring,
      abs_of_pos (mul_pos ha hM)] at area
    dsimp [s]
    linarith only [area]
  have hBCD : s ≤ d * M := by
    have area  := two_le_abs (area_of_le_min hmin 2 3 4)
    change 2 * (93 / 2000) ≤ |sarea (b,0) (c,0) (1,d)| at area
    rw [show sarea (b,0) (c,0) (1,d) = d * M by unfold sarea M; ring,
      abs_of_pos (mul_pos hd hM)] at area
    dsimp [s]
    linarith only [area]
  have hABH : s ≤ b * L := by
    have area  := two_le_abs (area_of_le_min hmin 0 2 1)
    change 2 * (93 / 2000) ≤ |sarea (0,a) (b,0) (0,h)| at area
    rw [show sarea (0,a) (b,0) (0,h) = b * L by unfold sarea L; ring,
      abs_of_pos (mul_pos hb hL)] at area
    dsimp [s]
    linarith only [area]
  have hCDE : s ≤ (1 - c) * R := by
    have area  := two_le_abs (area_of_le_min hmin 3 4 5)
    change 2 * (93 / 2000) ≤ |sarea (c,0) (1,d) (1,e)| at area
    rw [show sarea (c,0) (1,d) (1,e) = (1-c) * R by unfold sarea R; ring,
      abs_of_pos (mul_pos (sub_pos.mpr hc) hR)] at area
    dsimp [s]
    linarith only [area]
  have hLM : L * M ≤ M - s := by
    have hm := mul_le_mul_of_nonneg_right hh.le hM.le
    dsimp [L]
    linarith only [hABC, hm]
  have hRM : R * M ≤ M - s := by
    have hm := mul_le_mul_of_nonneg_right he.le hM.le
    dsimp [R]
    linarith only [hBCD, hm]
  have hbudget : 2*s*M ≤ (1-M)*(M-s) := by
    have h₁ := mul_le_mul_of_nonneg_left hLM hb.le
    have h₂ := mul_le_mul_of_nonneg_left hRM (sub_nonneg.mpr hc.le)
    have h₃ := mul_le_mul_of_nonneg_right hABH hM.le
    have h₄ := mul_le_mul_of_nonneg_right hCDE hM.le
    dsimp [M] at *
    linarith only [h₁, h₂, h₃, h₄]
  have hpoly : M^2 - (1-s)*M+s ≤ 0 := by linarith only [hbudget]
  have upper {u : ℝ} (hu : u^2 - (1-s)*u+s ≤ 0) : u < 79 / 100 := by
    by_contra! hbad
    have hp := mul_nonneg (sub_nonneg.mpr hbad) (show 0 ≤ u + 79/100 - (1-s) by
      dsimp [s]; linarith)
    dsimp [s] at hp hu
    nlinarith only [hp, hu]
  have hMhi := upper hpoly
  have hMlo : 117 / 1000 < M := by
    have hs' := upper (u := 1-s-M) (by linarith only [hpoly])
    dsimp [s] at hs'
    linarith only [hs']
  have ha₁ : 93 / 790 < a := by
    have hs' := mul_lt_mul_of_pos_left hMhi ha
    dsimp [s] at hABC
    linarith only [hs', hABC]
  have hd₁ : 93 / 790 < d := by
    have hs' := mul_lt_mul_of_pos_left hMhi hd
    dsimp [s] at hBCD
    linarith only [hs', hBCD]
  have hLhi : L < 697 / 790 := by dsimp [L]; linarith only [hh, ha₁]
  have hRhi : R < 697 / 790 := by dsimp [R]; linarith only [he, hd₁]
  have hb₁ : 7347 / 69700 < b := by
    have hm := mul_lt_mul_of_pos_left hLhi hb
    dsimp [s] at hABH
    linarith only [hABH, hm]
  have hc₁ : 7347 / 69700 < 1 - c := by
    have hm := mul_lt_mul_of_pos_left hRhi (sub_pos.mpr hc)
    dsimp [s] at hCDE
    linarith only [hCDE, hm]
  exact ⟨hA, hMlo, hMhi, ha₁, hd₁, hLhi, hRhi, hb₁, hc₁,
    hb₁.trans_le hbf, by linarith only [hc₁, hfc]⟩

/-- The box for the free points follows from the three actual double sides. -/
theorem interiorBounds {a h b c d e f : ℝ} {X Y Z : Point}
    (B : BoundaryBounds a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    (i : Fin 10) (hi : 7 ≤ i.val) (hiSq : InOpenSquare (sevenConfig a h b c d e f X Y Z i)) :
    let P := sevenConfig a h b c d e f X Y Z i
    7347 / 69700 < P.1 ∧ P.1 < 1 - 7347 / 69700 ∧ 93 / 790 < P.2 := by
  dsimp only
  let P := sevenConfig a h b c d e f X Y Z i
  have hne (k : Fin 10) (hk : k.val < 7) : k ≠ i := fun e => by rw [e] at hk; omega
  have hL := two_le_abs (area_of_le_min hmin 1 0 i (by decide) (hne 0 (by decide)) (hne 1 (by decide)))
  have hR := two_le_abs (area_of_le_min hmin 4 5 i (by decide) (hne 5 (by decide)) (hne 4 (by decide)))
  have hM := two_le_abs (area_of_le_min hmin 2 3 i (by decide) (hne 3 (by decide)) (hne 2 (by decide)))
  change 2 * (93 / 2000) ≤ |sarea (0,h) (0,a) P| at hL
  change 2 * (93 / 2000) ≤ |sarea (1,d) (1,e) P| at hR
  change 2 * (93 / 2000) ≤ |sarea (b,0) (c,0) P| at hM
  rw [show sarea (0,h) (0,a) P = (h-a)*P.1 by unfold sarea; ring] at hL
  rw [show sarea (1,d) (1,e) P = (e-d)*(1-P.1) by unfold sarea; ring] at hR
  rw [show sarea (b,0) (c,0) P = (c-b)*P.2 by unfold sarea; ring] at hM
  have hP₀ : 0 ≤ P.1 := hiSq.1.le
  have hP₁ : 0 ≤ 1 - P.1 := sub_nonneg.mpr hiSq.2.1.le
  have hP₂ : 0 ≤ P.2 := hiSq.2.2.1.le
  -- The anchor differences are nonnegative, by the cyclic anchor order.
  have hcase {k z U : ℝ} (hz : 0 ≤ z) (hk : k < U) (hk₀ : 0 ≤ k)
      (h : 2 * (93 / 2000) ≤ |k*z|) : 93 / 1000 < U*z := by
    rw [abs_of_nonneg (mul_nonneg hk₀ hz)] at h
    have hz' := pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 2 * (93 / 2000)).trans_le h) hk₀
    have hh := mul_lt_mul_of_pos_right hk hz'
    linarith only [hh, h]
  obtain ⟨⟨_, ha, _, _, hb, _, _, hd, _, _, _⟩, _, _⟩ := B.anchors
  have hl := hcase hP₀ B.leftSpan (sub_nonneg.mpr ha.le) hL
  have hr := hcase hP₁ B.rightSpan (sub_nonneg.mpr hd.le) hR
  have hm := hcase hP₂ B.bottomUpper (sub_nonneg.mpr hb.le) hM
  exact ⟨by linarith only [hl], by linarith only [hr], by linarith only [hm]⟩

end Heilbronn.Ten.SevenBoundary
