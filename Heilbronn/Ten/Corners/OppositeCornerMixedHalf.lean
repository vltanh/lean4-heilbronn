module

public import Heilbronn.Ten.Corners.OppositeCornerBounds

/-!
# An upper half with one noncentral free point

Sections 1–4 of `n10/hand/C2_MIXED.md`. The lower central mate preserves
the two-point fan bound in AEH. The line through the two upper points
has two possible orientations after the HFQ fan case is excluded.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Nine.OppositeCorners

private abbrev σ : ℝ := 93 / 1000
private abbrev a : ℝ := 69 / 100
private abbrev c : ℝ := 89 / 100

/-- The large contact and the two bounds on the other contact offset in
an upper half with one cell-I and one cell-II point. -/
theorem mixed_half_offsets {h f : ℝ} {P Q : Point}
    (hh : 0 < h) (hh₁ : h < 1) (hf : 0 < f) (hf₁ : f < 1) (hhc : h ≤ 89 / 100)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPI : CellI h f P) (hQII : CellII h f Q) :
    69 / 100 < h ∧ 3 / 10 < 1 - f ∧ 1 - f < 69 / 100 := by
  have hs : 0 < σ := by norm_num
  have hm' : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by dsimp [σ]; linarith only [hm]
  have hmP := hm.trans (min_anchor_le h f P Q).1
  have hmQ := hm.trans (min_anchor_le h f P Q).2
  have hmH : 93 / 2000 ≤ minTriangleArea ![(0, 0), (1, 1), (0, h), P, Q] :=
    hm.trans (Heilbronn.Nine.OppositeCorners.min_sub _ 0 1 2 4 5 (by decide))
  have hH := two_ccw (t := σ / 2) (by norm_num) (Endpoint.in_AEH hh hh₁ hf hf₁ hP hmP hPI.2.1)
    (Endpoint.in_AEH hh hh₁ hf hf₁ hQ hmQ hQII.2.1) (by dsimp [σ]; linarith only [hmH])
  have hsqrt : (173 / 100 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have ha : a < h := by
    simp [sarea] at hH
    dsimp [σ, a] at *
    linarith only [hH, hsqrt]
  have hin := inTri_AFH hh hh₁ hf hf₁ hs hP (hm'.trans (min_anchor_le h f P Q).1) hPI.1 hPI.2.2
  have hAFH := AFH_bound (hm'.trans (min_anchor_le h f P Q).1) hin
  obtain ⟨_, _, _, _, _, _, _, hEFH⟩ :=
    anchor_area_bounds h f σ hh hh₁ hf hf₁ hs P hP (hm'.trans (min_anchor_le h f P Q).1)
  have hAFH' := hAFH.trans (mul_le_mul_of_nonneg_right hhc hf.le)
  have hE' := hEFH.trans_lt (mul_lt_mul_of_pos_right (sub_lt_sub_left ha 1) (sub_pos.mpr hf₁))
  dsimp [σ, a] at *
  exact ⟨ha, by linarith only [hE'], by linarith only [hAFH']⟩

private theorem no_mixed_HFQ_polynomial {h β : ℝ} (hh : 0 < h) (hβ : 3 / 10 ≤ β)
    (ha : σ ≤ (1 - h) * β)
    (hle : σ * (2 * h + 2 * β - h * β) ≤ h * β * (1 - β)) : False := by
  let z := β - 9 / 20
  have hb : 0 < β := by linarith only [hβ]
  have hs : 0 < σ := by norm_num
  have hc : 2 * σ * β ≤ h * (β * (1 - β) - σ * (2 - β)) := by nlinarith only [hle]
  have ht : 0 < β * (1 - β) - σ * (2 - β) := by
    have hpos := mul_pos (mul_pos two_pos hs) hb
    exact pos_of_mul_pos_right (hpos.trans_le hc) hh.le
  have hu := mul_le_mul_of_nonneg_right hc hb.le
  have hv := mul_le_mul_of_nonneg_right
    (show h * β ≤ β - σ by nlinarith only [ha]) ht.le
  have hp : β^3 - β^2 + (3 * σ + σ^2) * β - 2 * σ^2 ≤ 0 := by
    dsimp [σ] at *
    nlinarith only [hu, hv]
  have hq := mul_nonneg (sq_nonneg z) (show 0 ≤ z + 3 / 20 by dsimp [z]; linarith only [hβ])
  have hr := sq_nonneg (z - 4851 / 400000)
  dsimp [z, σ] at *
  nlinarith only [hp, hq, hr]

/-- The H-sign is positive. The E-sign is either negative, giving the
EFP fan bound, or positive, giving the weighted pair-line inequality. -/
theorem mixed_half_orientations {h f : ℝ} {P Q : Point}
    (hh : 0 < h) (hh₁ : h < 1) (hf : 0 < f) (hf₁ : f < 1) (hhc : h ≤ 89 / 100)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPI : CellI h f P) (hQII : CellII h f Q) :
    0 < sarea P Q (0, h) ∧
      ((sarea P Q (1, 1) < 0 ∧ 3 * (93 / 1000) ≤ (1 - f) * (1 - P.2)) ∨
       0 < sarea P Q (1, 1)) := by
  have hs : 0 < σ := by norm_num
  have hm' : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by dsimp [σ]; linarith only [hm]
  have hmP := hm'.trans (min_anchor_le h f P Q).1
  obtain ⟨ha, hb, hc⟩ := mixed_half_offsets hh hh₁ hf hf₁ hhc hP hQ hm hPI hQII
  obtain ⟨_, dF, hnot⟩ := pair_I_II_signs h f σ hh hh₁ hf hf₁ hs P Q hP hQ hm' hPI hQII
  obtain ⟨_, _, _, _, _, _, _, hab⟩ := anchor_area_bounds h f σ hh hh₁ hf hf₁ hs P hP hmP
  have adH : σ ≤ |sarea P Q (0, h)| := abs_sarea_ge hm' 4 5 2
  have adE : σ ≤ |sarea P Q (1, 1)| := abs_sarea_ge hm' 4 5 1
  rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs adH) with dH | dH <;>
    rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs adE) with dE | dE
  · exact (hnot ⟨dH, dE⟩).elim
  · have hin : InTriangle P (0, h) Q (f, 1) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [sarea_cycle, sarea_swap₂₃]; exact neg_pos.mpr dH
      · rwa [sarea_cycle]
      · rw [sarea_swap₁₂]; exact neg_pos.mpr hPI.2.2
    have hβh : 1 - f ≤ h := by linarith only [ha, hc]
    have hbound := (inTriangle_HFQ_bounds h f σ hh hh₁ hf hf₁ hs P Q hP hQ hm' hQII hin hβh).2
    exact (no_mixed_HFQ_polynomial hh hb.le hab (by nlinarith only [hbound])).elim
  · exact ⟨dH, Or.inl ⟨dE, (pair_I_II_bounds_of_dE_neg h f σ hh hh₁ hf hf₁ hs P Q hP hQ
      hm' hPI hQII dH dE).1⟩⟩
  · exact ⟨dH, Or.inr dE⟩

private def mixedCornerGap (h b β : ℝ) : ℝ :=
  h * b + h * σ - (h * (1 - β) + b) * (1 - 3 * σ / β)

private theorem mixedCornerGap_pos {h b β : ℝ} (hh : a ≤ h) (hb : a ≤ b)
    (hβ₀ : 3 / 10 ≤ β) (hβ₁ : β ≤ a) : 0 < mixedCornerGap h b β := by
  have hβ : 0 < β := by linarith only [hβ₀]
  have ha : 0 < a := by norm_num
  have hB : 0 ≤ h - 1 + 3 * σ / β := by
    have hq := div_le_div_of_nonneg_left (by norm_num : 0 ≤ 3 * σ) hβ hβ₁
    dsimp [a, σ] at *
    linarith only [hq, hh]
  have hH : 0 ≤ a + σ - (1 - β) * (1 - 3 * σ / β) := by
    have hba : β ≤ 1 := hβ₁.trans (by norm_num)
    have hq := mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ 3 * σ / β by positivity)
    dsimp [a, σ] at *
    nlinarith only [hq, hβ₀]
  have hm : mixedCornerGap a a β ≤ mixedCornerGap h b β := by
    have he : mixedCornerGap h b β - mixedCornerGap a a β =
        (b - a) * (h - 1 + 3 * σ / β) +
          (h - a) * (a + σ - (1 - β) * (1 - 3 * σ / β)) := by unfold mixedCornerGap; ring
    linarith only [he, mul_nonneg (sub_nonneg.mpr hb) hB, mul_nonneg (sub_nonneg.mpr hh) hH]
  have hq : 0 ≤ 6 * σ / (a * β) - 1 := by
    have hqa : a * β ≤ 6 * σ := by
      have hb := mul_le_mul_of_nonneg_left hβ₁ ha.le
      dsimp [a, σ] at *
      linarith only [hb]
    exact sub_nonneg.mpr ((le_div_iff₀ (mul_pos ha hβ)).2 (by simpa using hqa))
  have hmin : mixedCornerGap a a a ≤ mixedCornerGap a a β := by
    have he : mixedCornerGap a a β - mixedCornerGap a a a =
        a * (a - β) * (6 * σ / (a * β) - 1) := by
      dsimp [mixedCornerGap, a, σ]
      field_simp
      ring
    linarith only [he, mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hβ₁)) hq]
  exact (by norm_num [mixedCornerGap, a, σ] : 0 < mixedCornerGap a a a).trans_le (hmin.trans hm)

private theorem first_mixed_in_corner {h b f : ℝ} {P : Point}
    (hh : a ≤ h) (hb : a ≤ b) (hf : 0 ≤ f)
    (hβ₀ : 3 / 10 ≤ 1 - f) (hβ₁ : 1 - f ≤ a)
    (hL : σ ≤ f * P.2 - P.1) (hfan : 3 * σ ≤ (1 - f) * (1 - P.2)) :
    0 < h * b - h * P.1 - b * P.2 := by
  have ha : 0 < a := by norm_num
  have hp : 0 < 1 - f := by linarith only [hβ₀]
  have hy : P.2 ≤ 1 - 3 * σ / (1 - f) := by
    have h := (div_le_iff₀ hp).mpr (by nlinarith only [hfan] : 3 * σ ≤ (1 - P.2) * (1 - f))
    linarith only [h]
  have hL' : P.1 ≤ f * P.2 - σ := by linarith only [hL]
  have hxy := mul_le_mul_of_nonneg_left hL' (ha.le.trans hh)
  have hHy := mul_le_mul_of_nonneg_left hy
    (add_nonneg (mul_nonneg (ha.le.trans hh) hf) (ha.le.trans hb))
  have hb' := mixedCornerGap_pos hh hb hβ₀ hβ₁
  unfold mixedCornerGap at hb'
  rw [sub_sub_cancel] at hb'
  have hxy' : h * P.1 + b * P.2 ≤ (h * f + b) * P.2 - h * σ := by
    nlinarith only [hxy]
  have hbound := hxy'.trans (sub_le_sub_right hHy (h * σ))
  have hpos := hbound.trans_lt ((sub_lt_iff_lt_add).mpr (sub_pos.mp hb'))
  linarith only [hpos]

private theorem second_mixed_in_corner {h b x w : ℝ}
    (hh : a < h) (hb : a < b) (hhc : h ≤ c) (hbc : b ≤ c)
    (hw : σ < w)
    (hprod : h * σ ≤ (h * (1 - x) - w) * (w - σ)) :
    h * x + b * (x + w) - h * b < σ := by
  let z := w - σ
  let K := h + b - h * b
  let T : ℝ := 88467 / 100000
  let M : ℝ := 763061 / 445000
  have hz : 0 < z := sub_pos.mpr hw
  have ha : 0 < a := by norm_num
  have h₀ : 0 < h := ha.trans hh
  have b₀ : 0 < b := ha.trans hb
  have hc : 0 < c := by norm_num
  have hh₁ : h ≤ 1 := hhc.trans (by norm_num)
  have hb₁ : b ≤ 1 := hbc.trans (by norm_num)
  have hK₀ : 0 < K := by
    dsimp [K]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh₁) b₀.le, h₀]
  have hx : h * x ≤ h - w - h * σ / z := by
    have ht := (div_le_iff₀ hz).mpr hprod
    linarith only [ht]
  have hfirst : h * x + b * (x + w) - h * b ≤
      K * (1 - σ / h) - K * z / h - σ * (h + b) / z := by
    have e : (h + b) / h * (h - w - h * σ / z) + b * w - h * b =
        K * (1 - σ / h) - K * z / h - σ * (h + b) / z := by
      dsimp [K, z, σ]
      field_simp
      ring
    have eX : (h + b) / h * (h * x) = (h + b) * x := by field_simp
    have hx' := mul_le_mul_of_nonneg_left hx (show 0 ≤ (h + b) / h by positivity)
    rw [eX] at hx'
    nlinarith only [e, hx']
  have hKc : K ≤ c * (2 - c) := by
    dsimp [K]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhc) (sub_nonneg.mpr hb₁),
      mul_nonneg (sub_nonneg.mpr hbc) (show 0 ≤ 1 - c by norm_num)]
  have hf₀ : 0 ≤ 1 - σ / h := by
    rw [sub_nonneg, div_le_iff₀ h₀, one_mul]
    dsimp [a, σ] at *
    linarith only [hh]
  have hfirstmax : K * (1 - σ / h) ≤ T := by
    have hd := div_le_div_of_nonneg_left (by norm_num : 0 ≤ σ) h₀ hhc
    have hp := mul_le_mul hKc (sub_le_sub_left hd 1) hf₀ (show 0 ≤ c * (2 - c) by norm_num)
    norm_num [c, σ, T] at hp ⊢
    exact hp
  have hM : M ≤ K * (h + b) / h := by
    have hKlo : h + a - h * a ≤ K := by
      dsimp [K]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hh₁)]
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul hKlo (add_le_add_right hb.le h) (by positivity : 0 ≤ h + a) hK₀.le) h₀.le
    apply le_trans _ hbound
    have hcoeff : 0 ≤ a^2 / (h * c) - (1 - a) := by
      have hcomp := div_le_div_of_nonneg_left (sq_nonneg a) (mul_pos h₀ hc)
        (mul_le_mul_of_nonneg_right hhc hc.le)
      have hnum : 1 - a ≤ a^2 / (c * c) := by norm_num
      exact sub_nonneg.mpr (hnum.trans hcomp)
    have he : (h + a - h * a) * (h + a) / h - M = (c - h) * (a^2 / (h * c) - (1 - a)) := by
      dsimp [c, a, M]
      field_simp
      ring
    linarith only [he, mul_nonneg (sub_nonneg.mpr hhc) hcoeff]
  by_contra! hn
  let U := K * z / h
  let V := σ * (h + b) / z
  have hUV : U + V ≤ T - σ := by
    have he : K * (1 - σ / h) - K * z / h - σ * (h + b) / z =
        K * (1 - σ / h) - (U + V) := by dsimp only [U, V]; ring
    have hb := le_sub_iff_add_le.mp (hn.trans (hfirst.trans_eq he))
    rw [add_comm] at hb
    exact le_sub_iff_add_le.mpr (hb.trans hfirstmax)
  have hUV₀ : 0 ≤ U + V := by dsimp [U, V]; positivity
  have hsq := pow_le_pow_left₀ hUV₀ hUV 2
  have hmult : U * V = σ * (K * (h + b) / h) := by
    dsimp [U, V]
    field_simp
  have hmin := mul_le_mul_of_nonneg_left hM (show 0 ≤ σ by norm_num)
  have hdisc : (T - σ)^2 < 4 * σ * M := by norm_num [T, σ, M]
  have hdim : 4 * (U * V) ≤ (U + V) ^ 2 := by nlinarith only [sq_nonneg (U - V)]
  have hmin' : 4 * σ * M ≤ 4 * (U * V) := by
    rw [hmult]
    linarith only [hmin]
  exact (not_le_of_gt hdisc) (hmin'.trans (hdim.trans hsq))

/-- A cell-I upper point lies inside the lower-left corner triangle when
the other contact there exceeds `69/100`. -/
theorem mixed_noncentral_in_AHB {h b f : ℝ} {P Q : Point}
    (hh : 0 < h) (hh₁ : h < 1) (hf : 0 < f) (hf₁ : f < 1)
    (hhc : h ≤ 89 / 100) (hb : 69 / 100 < b) (hbc : b ≤ 89 / 100)
    (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (halfSquareConfig h f P Q))
    (hPI : CellI h f P) (hQII : CellII h f Q)
    (hB : 93 / 1000 ≤ |sarea (b, 0) (0, h) P|) :
    InTriangle P (0, 0) (b, 0) (0, h) := by
  have hs : 0 < σ := by norm_num
  have hm' : σ / 2 ≤ minTriangleArea (halfSquareConfig h f P Q) := by dsimp [σ]; linarith only [hm]
  obtain ⟨ha, hβ₀, hβ₁⟩ := mixed_half_offsets hh hh₁ hf hf₁ hhc hP hQ hm hPI hQII
  obtain ⟨dH, hcase⟩ := mixed_half_orientations hh hh₁ hf hf₁ hhc hP hQ hm hPI hQII
  obtain ⟨hw, hx, _, hPL, hPK, _, _, _⟩ :=
    anchor_area_bounds h f σ hh hh₁ hf hf₁ hs P hP (hm'.trans (min_anchor_le h f P Q).1)
  obtain ⟨hv, _, _, _, _, _, _, _⟩ :=
    anchor_area_bounds h f σ hh hh₁ hf hf₁ hs Q hQ (hm'.trans (min_anchor_le h f P Q).2)
  have hBx : 0 < P.1 := by
    apply pos_of_mul_pos_right (hs.trans_le hx) hh.le
  have hBy : 0 < P.2 := hBx.trans (sub_pos.mp (hs.trans_le hw))
  have hhh : a < h := ha
  have hbb : a < b := hb
  have heB : sarea (b, 0) (0, h) P = h * b - h * P.1 - b * P.2 := by unfold sarea; ring
  have hmid : 0 < sarea (b, 0) (0, h) P := by
    rw [heB]
    rcases hcase with ⟨_, hfan⟩ | dE
    · have hpL := ge_of_abs_ge hPL hPI.1.le
      unfold lineL sarea at hpL
      exact first_mixed_in_corner hhh.le hbb.le hf.le hβ₀.le hβ₁.le (by linarith only [hpL]) hfan
    · have hK := ge_of_abs_ge hPK hPI.2.1.le
      have hda : σ ≤ |sarea P Q (0, h)| := abs_sarea_ge hm' 4 5 2
      have hdb : σ ≤ |sarea P Q (1, 1)| := abs_sarea_ge hm' 4 5 1
      have hp := (weighted_identity_bounds h σ hs P Q (hs.trans_le hw) hK
        (ge_of_abs_ge hda dH.le) (ge_of_abs_ge hdb dE.le) hv hx).1
      have hv' : (P.2 - P.1) - (Q.2 - Q.1) ≤ (P.2 - P.1) - σ := sub_le_sub_left hv _
      have hlim := hp.trans (mul_le_mul_of_nonneg_left hv' (hs.le.trans hK))
      have hpositive := (mul_pos hh hs).trans_le hlim
      have hws := pos_of_mul_pos_right hpositive (hs.le.trans hK)
      rw [(lineL_lineK_lineN_eq h f P).2.1] at hlim
      have ht := second_mixed_in_corner hhh hbb hhc hbc (sub_pos.mp hws) hlim
      have hcoord : P.1 + (P.2 - P.1) = P.2 := by ring
      rw [hcoord] at ht
      rw [heB] at hB
      rcases le_abs'.1 hB with hn | hp
      · dsimp [σ] at ht
        linarith only [ht, hn]
      · exact hs.trans_le hp
  refine ⟨?_, hmid, ?_⟩
  · simpa [sarea] using mul_pos ((by norm_num : (0 : ℝ) < 69 / 100).trans hb) hBy
  · simpa [sarea] using mul_pos hh hBx

end Heilbronn.Ten.OppositeCorners
