module

public import Heilbronn.Ten.Corners.OppositeCornerMixedCentralBounds

/-!
# One mixed half and one central half

Sections 2–4 of `n10/hand/C2_MIXED_CENTRAL.md`. The three central
points lie in the quadrilateral EFPB. Its diagonal BF splits it
into two triangles that can hold at most one further point each.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Nine.OppositeCorners
open Nine.QuadrilateralHull (ConvexQuad InQuad)

private abbrev σ : ℝ := 93 / 1000

private theorem half_member {P : Fin 10 → Point} (hC : IsC2 P) {i : Fin 10}
    (hi : i ∈ upper P) : P i ∈ halfSquare := by
  have hi' : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hi
  have hX := square_of_isC2 hC i
  exact ⟨hX.1, hi'.2.le, hX.2.2.2⟩

/-- Determinant clearance for two anchors and one free point. -/
theorem abs_free {P : Fin 10 → Point} {a b i : Fin 10} {s : ℝ}
    (hm : s / 2 ≤ minTriangleArea P)
    (ha : a.val < 6) (hb : b.val < 6) (hab : a ≠ b) (hi : 6 ≤ i.val) :
    s ≤ |sarea (P a) (P b) (P i)| :=
  abs_sarea_ge hm a b i hab (by rintro rfl; omega) (by rintro rfl; omega)

/-- Determinant clearance for one anchor and two distinct free points. -/
theorem abs_pair {P : Fin 10 → Point} {a i j : Fin 10} {s : ℝ}
    (hm : s / 2 ≤ minTriangleArea P)
    (ha : a.val < 6) (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j) :
    s ≤ |sarea (P a) (P i) (P j)| :=
  abs_sarea_ge hm a i j (by rintro rfl; omega) hij (by rintro rfl; omega)

/-- A point strictly inside AHB has positive x-coordinate. -/
theorem positive_x_in_AHB {h b : ℝ} {P : Point} (hh : 0 < h)
    (hP : InTriangle P (0, 0) (b, 0) (0, h)) : 0 < P.1 := by
  have hp : 0 < h * P.1 := by simpa [sarea] using hP.2.2
  exact pos_of_mul_pos_right hp hh.le

/-- A point strictly inside AHB has positive y-coordinate. -/
theorem positive_y_in_AHB {h b : ℝ} {P : Point} (hb : 0 < b)
    (hP : InTriangle P (0, 0) (b, 0) (0, h)) : 0 < P.2 := by
  have hp : 0 < b * P.2 := by simpa [sarea] using hP.1
  exact pos_of_mul_pos_right hp hb.le

/-- A joining line from the upper half to the lower half has negative A sign. -/
theorem cross_A_neg {P Q : Point} (hx : 0 < P.1) (hP : P.1 < P.2)
    (hy : 0 ≤ Q.2) (hQ : Q.2 < Q.1) : sarea (0, 0) P Q < 0 := by
  have h₁ := mul_lt_mul_of_pos_left hQ hx
  have h₂ := mul_le_mul_of_nonneg_right hP.le (hy.trans hQ.le)
  unfold sarea
  nlinarith only [h₁, h₂]

/-- A joining line from the upper half to the lower half has positive E sign. -/
theorem cross_E_pos {P Q : Point} (hP₀ : P ∈ unitSquare) (hQ₀ : Q ∈ unitSquare)
    (hP : P.1 < P.2) (hQ : Q.2 < Q.1) : 0 < sarea (1, 1) P Q := by
  have hp : 0 < 1 - P.1 := sub_pos.mpr (hP.trans_le hP₀.2.2.2)
  have h₁ := mul_lt_mul_of_pos_left (sub_lt_sub_left hQ 1) hp
  have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hP.le 1) (sub_nonneg.mpr hQ₀.2.1)
  unfold sarea
  nlinarith only [h₁, h₂]

/-- Positive H sign for a line exiting AHB on the far side forces negative B sign. -/
theorem corner_exit_B_neg {h b x y u v : ℝ} (hx : x < b) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 < v)
    (hA : x * v < y * u) (hH : 0 < h * (u - x) - (y * u - x * v))
    (hT : h * (b - u) - b * v ≤ 0) (hh : 0 < h) :
    b * (y - v) - (y * u - x * v) < 0 := by
  by_cases hub : b ≤ u
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr hub), mul_pos hv (sub_pos.mpr hx)]
  · have hub' := lt_of_not_ge hub
    have hu' : 0 < u - x := by
      apply pos_of_mul_pos_right _ hh.le
      linarith only [hA, hH]
    by_contra! hn
    have hpos := mul_pos (sub_pos.mpr hub') hH
    have hnon := mul_nonneg hu hn
    have hbr := mul_nonpos_of_nonneg_of_nonpos hu'.le hT
    nlinarith only [hpos, hnon, hbr]

private theorem strict_edge_of_triangle {A B C X S T : Point} (hX : InTriangle X A B C)
    (ha : 0 ≤ sarea S T A) (hb : 0 ≤ sarea S T B) (hc : 0 ≤ sarea S T C)
    (hpos : 0 < sarea S T A ∨ 0 < sarea S T B ∨ 0 < sarea S T C) : 0 < sarea S T X := by
  have he : sarea A B C * sarea S T X =
      sarea B C X * sarea S T A + sarea C A X * sarea S T B + sarea A B X * sarea S T C := by
    unfold sarea
    ring
  apply pos_of_mul_pos_right _ (inTri_pos hX).le
  obtain ⟨x₁, x₂, x₃⟩ := hX
  rcases hpos with h | h | h
  · rw [he]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos x₂ h) (mul_nonneg x₃.le hb))
      (mul_nonneg x₁.le hc)
  · rw [he]
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg x₂.le ha) (mul_pos x₃ h))
      (mul_nonneg x₁.le hc)
  · rw [he]
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg x₂.le ha) (mul_nonneg x₃.le hb)) (mul_pos x₁ h)

private theorem split_at_other_diagonal {A B C D X : Point} (hq : ConvexQuad A B C D)
    (hx : InTriangle X A B C ∨ InTriangle X A C D) (hBD : sarea B D X ≠ 0) :
    InTriangle X A B D ∨ InTriangle X B C D := by
  obtain ⟨hABC, hBCD, hCDA, hDAB⟩ := hq
  have hABX : 0 < sarea A B X := by
    rcases hx with h | h
    · exact h.1
    · have hABD : 0 < sarea A B D := by rwa [sarea_cycle]
      exact strict_edge_of_triangle h (by rw [sarea_self₁₃]) hABC.le hABD.le (Or.inr (Or.inl hABC))
  have hBCX : 0 < sarea B C X := by
    rcases hx with h | h
    · exact h.2.1
    · have hBCA : 0 < sarea B C A := by rwa [sarea_cycle]
      exact strict_edge_of_triangle h hBCA.le (by rw [sarea_self₂₃]) hBCD.le (Or.inl hBCA)
  have hCDX : 0 < sarea C D X := by
    rcases hx with h | h
    · have hCDB : 0 < sarea C D B := by rwa [sarea_cycle]
      exact strict_edge_of_triangle h hCDA.le hCDB.le (by rw [sarea_self₁₃]) (Or.inl hCDA)
    · exact h.2.1
  have hDAX : 0 < sarea D A X := by
    rcases hx with h | h
    · have hDAC : 0 < sarea D A C := by rwa [sarea_cycle]
      exact strict_edge_of_triangle h (by rw [sarea_self₂₃]) hDAB.le hDAC.le (Or.inr (Or.inl hDAB))
    · exact h.2.2
  rcases lt_or_gt_of_ne hBD with h | h
  · exact Or.inr ⟨hBCX, hCDX, by rw [sarea_swap₁₂]; exact neg_pos.mpr h⟩
  · exact Or.inl ⟨hABX, h, hDAX⟩

private theorem lower_location {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hh₀ : 69 / 100 < h) (hh₁ : h ≤ 89 / 100) (hb₁ : b ≤ 89 / 100) (hd₀ : 11 / 100 ≤ d)
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i j : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j)
    (hiU : (c2Config h b d f W X Y Z i).1 < (c2Config h b d f W X Y Z i).2)
    (hjL : (c2Config h b d f W X Y Z j).2 < (c2Config h b d f W X Y Z j).1)
    (hjC : CellII b d (swapPt (c2Config h b d f W X Y Z j)))
    (hiT : InTriangle (c2Config h b d f W X Y Z i) (0, 0) (b, 0) (0, h))
    (hHF : σ ≤ (1 - h) * (1 - f))
    (hX : σ ≤ h * (c2Config h b d f W X Y Z i).1)
    (hF : σ ≤ f * (c2Config h b d f W X Y Z i).2 - (c2Config h b d f W X Y Z i).1)
    (hCnr : h * (c2Config h b d f W X Y Z i).1 + b * (c2Config h b d f W X Y Z i).2 ≤ h * b - σ) :
    InTriangle (c2Config h b d f W X Y Z j) (1, 1) (c2Config h b d f W X Y Z i) (b, 0) := by
  let S := c2Config h b d f W X Y Z
  let P := S i
  let Q := S j
  have hP := square_of_isC2 hC i
  have hQ := square_of_isC2 hC j
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have h₀ := hd.trans_le hdh
  have b₀ := hf.trans_le hfb
  have hs : 0 < σ := by norm_num
  have hPx : 0 < P.1 := positive_x_in_AHB h₀ hiT
  have hQx : 0 < Q.1 := hQ.2.2.1.trans_lt hjL
  have hAPQ : σ ≤ |sarea (0, 0) P Q| := abs_pair hm (a := 0) (by decide) hi hj hij
  have hHPQ : σ ≤ |sarea (0, h) P Q| := abs_pair hm (a := 2) (by decide) hi hj hij
  have hBPQ : σ ≤ |sarea (b, 0) P Q| := abs_pair hm (a := 3) (by decide) hi hj hij
  have hBHP : σ ≤ |sarea (b, 0) (0, h) P| :=
    abs_free hm (a := 3) (b := 2) (by decide) (by decide) (by decide) hi
  have hBHQ : σ ≤ |sarea (b, 0) (0, h) Q| :=
    abs_free hm (a := 3) (b := 2) (by decide) (by decide) (by decide) hj
  have hADQ : σ ≤ |sarea (0, 0) (1, d) Q| :=
    abs_free hm (a := 0) (b := 4) (by decide) (by decide) (by decide) hj
  have hBDQ : σ ≤ |sarea (b, 0) (1, d) Q| :=
    abs_free hm (a := 3) (b := 4) (by decide) (by decide) (by decide) hj
  have hABQ : σ ≤ |sarea (0, 0) (b, 0) Q| :=
    abs_free hm (a := 0) (b := 3) (by decide) (by decide) (by decide) hj
  have hV : 0 < Q.2 := by
    have e : sarea (0, 0) (b, 0) Q = b * Q.2 := by simp [sarea]
    rw [e, abs_of_nonneg (mul_nonneg b₀.le hQ.2.2.1)] at hABQ
    exact pos_of_mul_pos_right (hs.trans_le hABQ) b₀.le
  have eAD : sarea (0, 0) (1, d) Q = -lineL d (swapPt Q) := by simp only [sarea, lineL, swapPt]; ring
  have eBD : sarea (b, 0) (1, d) Q = -lineN b d (swapPt Q) := by simp only [sarea, lineN, swapPt]; ring
  have eA : sarea (0, 0) P Q = -(P.2 * Q.1 - P.1 * Q.2) := by simp [sarea]
  have eH : sarea (0, h) P Q = h * (Q.1 - P.1) - (P.2 * Q.1 - P.1 * Q.2) := by unfold sarea; ring
  have eB : sarea (b, 0) P Q = b * (P.2 - Q.2) - (P.2 * Q.1 - P.1 * Q.2) := by unfold sarea; ring
  have eHB : sarea (b, 0) (0, h) Q = h * b - h * Q.1 - b * Q.2 := by unfold sarea; ring
  have hD := ge_of_abs_ge hADQ (by rw [eAD]; exact neg_nonneg.mpr hjC.1.le)
  have hK := ge_of_abs_ge hBDQ (by rw [eBD]; exact neg_nonneg.mpr hjC.2.2.le)
  have hD' : σ ≤ Q.2 - d * Q.1 := by simpa [sarea] using hD
  have hK' : σ ≤ b * d - d * Q.1 + (1 - b) * Q.2 := by unfold sarea at hK; nlinarith only [hK]
  have hnA := cross_A_neg hPx hiU hQ.2.2.1 hjL
  have hProd : σ ≤ P.2 * Q.1 - P.1 * Q.2 := by rwa [abs_of_neg hnA, eA, neg_neg] at hAPQ
  have hH' : 0 < sarea (0, h) P Q := by
    rw [eH]
    exact mixed_cross_H_pos hh₀ hh₁ b₀ hb₁ hf hd₀ hPx hP.2.2.1 hQx hHF hF hCnr hD' hProd
      (by rwa [← eH])
  have noCorner : sarea (b, 0) (0, h) Q < 0 := by
    by_contra! hn
    have hsmall : h * b - h * P.1 - b * P.2 < 3 * σ := by
      have h := noncentral_lower_fan_bound (h := b) b₀ h₀ hb₁ hh hf.le hP.2.2.1 hHF hX hF
      dsimp [σ]
      nlinarith only [h]
    have hBpos : 0 < sarea (b, 0) P Q := by
      rcases lt_or_gt_of_ne (ne_zero_of_abs_ge hs hBPQ) with hB | hB
      · exfalso
        have h₁ : 0 < sarea P (b, 0) Q := by rw [sarea_swap₁₂]; exact neg_pos.mpr hB
        have ha : σ ≤ |sarea P (b, 0) Q| := by rwa [sarea_swap₁₂, abs_neg]
        have hfan := three_le_of_inTriangle ⟨hs.trans_le (ge_of_abs_ge hBHQ hn), hH', h₁⟩ hBHQ hHPQ ha
        unfold sarea at hfan
        nlinarith only [hfan, hsmall]
      · exact hB
    have hQcap := ge_of_abs_ge hBHQ hn
    rw [eHB] at hQcap
    have hU : Q.1 < b := by
      have hY := mul_nonneg b₀.le hQ.2.2.1
      by_contra! hn
      nlinarith only [hQcap, hY, mul_le_mul_of_nonneg_left hn h₀.le, hs]
    have hV' : Q.2 < h := by
      have hY := mul_nonneg h₀.le hQ.1
      by_contra! hn
      nlinarith only [hQcap, hY, mul_le_mul_of_nonneg_left hn b₀.le, hs]
    exact mixed_cross_inside_cut_false h₀ hh₁ b₀ hb₁ hf hQx hU hV' hHF hX hF hD' hK' hQcap
      (by rw [← eH]; exact ge_of_abs_ge hHPQ hH'.le) (by rw [← eB]; exact ge_of_abs_ge hBPQ hBpos.le)
  have hPcap : P.1 < b := by
    by_contra! hn
    nlinarith only [hCnr, hs, mul_nonneg b₀.le hP.2.2.1, mul_le_mul_of_nonneg_left hn h₀.le]
  have hBneg : sarea (b, 0) P Q < 0 := by
    rw [eB]
    exact corner_exit_B_neg hPcap hP.2.2.1 hQ.1 hV (by linarith only [hProd, hs])
      (by rwa [← eH]) (by rw [eHB] at noCorner; nlinarith only [noCorner]) h₀
  refine ⟨cross_E_pos hP hQ hiU hjL, ?_, ?_⟩
  · rw [sarea_swap₁₂]; exact neg_pos.mpr hBneg
  · rw [show sarea (b, 0) (1, 1) Q = lineK b (swapPt Q) by simp only [lineK, swapPt, sarea]; ring]
    exact hjC.2.1

/-- A list of five pairwise distinct indices gives an injective vector. -/
theorem injective_five {a b c d e : Fin 10}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := by
  rw [← List.nodup_ofFn]
  simp [List.ofFn_succ, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

/-- Two free points cannot lie strictly inside a triangle this small. -/
theorem two_small_false {A B C X Y : Point}
    (hX : InTriangle X A B C) (hY : InTriangle Y A B C)
    (hSmall : sarea A B C < 34689 / 50000)
    (hm : 93 / 2000 ≤ minTriangleArea ![A, B, C, X, Y]) : False := by
  have h := two_ccw (by norm_num : 0 < (93 / 2000 : ℝ)) hX hY hm
  have hroot : (173 / 100 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h, hSmall, hroot]

set_option maxHeartbeats 900000 in
/-- The upper half cannot be mixed toward A if both lower points are central. -/
theorem mixed_upper_A_central_lower_excluded {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hu : ∃ i ∈ upper (c2Config h b d f W X Y Z), CellI h f (c2Config h b d f W X Y Z i))
    (hl : ∀ j ∈ lower (c2Config h b d f W X Y Z), CellII b d (swapPt (c2Config h b d f W X Y Z j))) :
    False := by
  classical
  let P := c2Config h b d f W X Y Z
  obtain ⟨i, hiU, hiI⟩ := hu
  obtain ⟨j, hij, hjU, hiS, hjS, hjC, hmIJ⟩ := upper_mate_of_cellI hA hC hm hiU hiI
  obtain ⟨k, l, hkl, hkL, hlL, hkS, hlS, hmKL⟩ := c2_lower_pair hC hm
  obtain ⟨hi, hiD⟩ : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hiU
  obtain ⟨hj, hjD⟩ : 6 ≤ j.val ∧ (P j).1 < (P j).2 := by simpa [upper] using hjU
  obtain ⟨hk, hkD⟩ : 6 ≤ k.val ∧ (P k).2 < (P k).1 := by simpa [lower] using hkL
  obtain ⟨hl', hlD⟩ : 6 ≤ l.val ∧ (P l).2 < (P l).1 := by simpa [lower] using hlL
  have hik : i ≠ k := by rintro rfl; exact hiD.asymm hkD
  have hil : i ≠ l := by rintro rfl; exact hiD.asymm hlD
  have hjk : j ≠ k := by rintro rfl; exact hjD.asymm hkD
  have hjl : j ≠ l := by rintro rfl; exact hjD.asymm hlD
  obtain ⟨hHcap, hBcap, _, hDcap⟩ := c2_contact_bounds hA hC hm
  have hd₀ : 11 / 100 ≤ d := by linarith only [hDcap]
  have hm' : σ / 2 ≤ minTriangleArea P := by dsimp [σ]; linarith only [hm]
  have hmIJ' : σ / 2 ≤ minTriangleArea (halfSquareConfig h f (P i) (P j)) := by
    dsimp [σ]; linarith only [hmIJ]
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have h₀ := hd.trans_le hdh
  have b₀ := hf.trans_le hfb
  have d₁ := hdh.trans_lt hh
  have f₁ := hfb.trans_lt hb
  have hs : 0 < σ := by norm_num
  obtain ⟨hhA, _, hβA⟩ := mixed_half_offsets h₀ hh hf f₁ hHcap.le hiS hjS hmIJ hiI hjC
  have hbA : 69 / 100 < b := by
    have h := (central_offset_bounds b₀ hb hd d₁ hkS hlS hmKL (hl k hkL) (hl l hlL)).1
    linarith only [h]
  let U := P i
  let V := P j
  have hU := square_of_isC2 hC i
  have hV := square_of_isC2 hC j
  obtain ⟨hiw, hix, hiy, hiL, _, _, _, hHF⟩ := anchor_area_bounds h f σ h₀ hh hf f₁ hs
    U hiS (hmIJ'.trans (min_anchor_le h f U V).1)
  obtain ⟨hjw, hjx, hjy, _, _, _, _, _⟩ := anchor_area_bounds h f σ h₀ hh hf f₁ hs
    V hjS (hmIJ'.trans (min_anchor_le h f U V).2)
  have hBHU : σ ≤ |sarea (b, 0) (0, h) U| :=
    abs_free hm' (a := 3) (b := 2) (by decide) (by decide) (by decide) hi
  have hBHV : σ ≤ |sarea (b, 0) (0, h) V| :=
    abs_free hm' (a := 3) (b := 2) (by decide) (by decide) (by decide) hj
  have hiT := mixed_noncentral_in_AHB h₀ hh hf f₁ hHcap.le hbA hBcap.le hiS hjS hmIJ hiI hjC hBHU
  have hF : σ ≤ f * U.2 - U.1 := by simpa [lineL, sarea] using ge_of_abs_ge hiL hiI.1.le
  have hCorner : h * U.1 + b * U.2 ≤ h * b - σ := by
    have h := ge_of_abs_ge hBHU hiT.2.1.le
    unfold sarea at h
    nlinarith only [h]
  have hkLoc := lower_location ⟨hd, hdh, hh, hf, hfb, hb⟩ hC hhA hHcap.le hBcap.le hd₀ hm'
    hi hk hik hiD hkD (hl k hkL) hiT hHF hix hF hCorner
  have hlLoc := lower_location ⟨hd, hdh, hh, hf, hfb, hb⟩ hC hhA hHcap.le hBcap.le hd₀ hm'
    hi hl' hil hiD hlD (hl l hlL) hiT hHF hix hF hCorner
  obtain ⟨hHpos, hOrient⟩ := mixed_half_orientations h₀ hh hf f₁ hHcap.le hiS hjS hmIJ hiI hjC
  obtain ⟨hAneg, hFpos, _⟩ := pair_I_II_signs h f σ h₀ hh hf f₁ hs U V hiS hjS hmIJ' hiI hjC
  have hHabs : σ ≤ |sarea U V (0, h)| := abs_sarea_ge hmIJ' 4 5 2
  have eH : sarea U V (0, h) = h * (V.1 - U.1) + U.1 * V.2 - V.1 * U.2 := by unfold sarea; ring
  have eB : sarea (b, 0) U V = b * (U.2 - V.2) - (U.2 * V.1 - U.1 * V.2) := by unfold sarea; ring
  have eHB : sarea (b, 0) (0, h) V = h * b - h * V.1 - b * V.2 := by unfold sarea; ring
  have heH := ge_of_abs_ge hHabs hHpos.le
  rw [eH] at heH
  have hvx : 0 < V.1 := pos_of_mul_pos_right (hs.trans_le hjx) h₀.le
  have hvy : 0 < V.2 := hvx.trans hjD
  have hVout : sarea (b, 0) (0, h) V < 0 := by
    by_contra! hn
    have h := ge_of_abs_ge hBHV hn
    rw [eHB] at h
    exact mixed_mate_corner_false hhA hHcap.le b₀ hBcap.le hf hvx hU.2.2.1 hHF hix hF hjw
      (by dsimp [σ] at h; linarith only [h]) heH
  have hUcap : U.1 < b := by
    by_contra! hn
    nlinarith only [hCorner, hs, mul_nonneg b₀.le hU.2.2.1, mul_le_mul_of_nonneg_left hn h₀.le]
  have hVB : sarea (b, 0) U V < 0 := by
    rw [eB]
    have ea : sarea U V (0, 0) = U.1 * V.2 - U.2 * V.1 := by unfold sarea; ring
    rw [ea] at hAneg
    exact corner_exit_B_neg hUcap hU.2.2.1 hV.1 hvy (sub_neg.mp hAneg)
      (by rw [eH] at hHpos; nlinarith only [hHpos])
      (by rw [eHB] at hVout; nlinarith only [hVout]) h₀
  have hjLoc : InTriangle V (1, 1) (f, 1) U ∨ InTriangle V (1, 1) U (b, 0) := by
    rcases hOrient with ⟨hEneg, _⟩ | hEpos
    · left
      refine ⟨?_, ?_, ?_⟩
      · rw [show sarea (1, 1) (f, 1) V = (1 - f) * (1 - V.2) by unfold sarea; ring]
        exact hs.trans_le hjy
      · rwa [← sarea_cycle]
      · rw [sarea_swap₂₃]; exact neg_pos.mpr hEneg
    · right
      refine ⟨?_, ?_, ?_⟩
      · rwa [← sarea_cycle]
      · rw [sarea_swap₁₂]; exact neg_pos.mpr hVB
      · unfold sarea
        nlinarith only [hjD, mul_nonneg b₀.le (sub_nonneg.mpr hV.2.2.2)]
  have eU : sarea (f, 1) U (b, 0) = b - U.1 - (b - f) * U.2 := by unfold sarea; ring
  have hQuad : ConvexQuad (1, 1) (f, 1) U (b, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show sarea (1, 1) (f, 1) U = (1 - f) * (1 - U.2) by unfold sarea; ring]
      exact hs.trans_le hiy
    · rw [eU]
      nlinarith only [hF, hs, mul_nonneg b₀.le (sub_nonneg.mpr hU.2.2.2)]
    · unfold sarea
      nlinarith only [hiD, mul_nonneg b₀.le (sub_nonneg.mpr hU.2.2.2)]
    · unfold sarea
      linarith only [f₁]
  have hLeft : sarea (1, 1) (f, 1) (b, 0) < 34689 / 50000 := by
    have he : sarea (1, 1) (f, 1) (b, 0) = 1 - f := by unfold sarea; ring
    rw [he]
    linarith only [hβA]
  have hRight : sarea (f, 1) U (b, 0) < 34689 / 50000 := by
    rw [eU]
    exact mixed_fan_area_lt hhA.le hHcap.le hfb hBcap.le hf hU.2.2.2 hHF hix hF
  let S : Fin 3 → Fin 10 := ![j, k, l]
  have hS : Function.Injective S := by
    rw [← List.nodup_ofFn]
    simp [S, List.ofFn_succ, hjk, hjl, hkl]
  have hSF (m : Fin 3) : 6 ≤ (S m).val := by fin_cases m; exacts [hj, hk, hl']
  have hSi (m : Fin 3) : S m ≠ i := by fin_cases m; exacts [hij.symm, hik.symm, hil.symm]
  have hSide (m : Fin 3) : InTriangle (P (S m)) (1, 1) (f, 1) U ∨
      InTriangle (P (S m)) (1, 1) U (b, 0) := by
    fin_cases m
    exacts [hjLoc, Or.inr hkLoc, Or.inr hlLoc]
  have hTri (m : Fin 3) : InTriangle (P (S m)) (1, 1) (f, 1) (b, 0) ∨
      InTriangle (P (S m)) (f, 1) U (b, 0) :=
    split_at_other_diagonal hQuad (hSide m) (ne_zero_of_abs_ge hs
      (abs_free hm' (a := 5) (b := 3) (by decide) (by decide) (by decide) (hSF m)))
  have hChoose (m : Fin 3) : ∃ c : Bool, if c then InTriangle (P (S m)) (1, 1) (f, 1) (b, 0)
      else InTriangle (P (S m)) (f, 1) U (b, 0) := by
    rcases hTri m with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  choose label hL using hChoose
  obtain ⟨p, q, hpq, hLabel⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by decide)
  have hpq' := hS.ne hpq
  obtain ⟨hp₁, hp₂, hp₃, hp₄, hp₅, hp₆⟩ := free_ne_anchors (hSF p)
  obtain ⟨hq₁, hq₂, hq₃, hq₄, hq₅, hq₆⟩ := free_ne_anchors (hSF q)
  have hlp := hL p
  have hlq := hL q
  rw [← hLabel] at hlq
  cases hc : label p
  · rw [hc] at hlp hlq
    have hsub : 93 / 2000 ≤ minTriangleArea ![(f, 1), U, (b, 0), P (S p), P (S q)] :=
      hm.trans (Heilbronn.Nine.OppositeCorners.min_sub P 5 i 3 (S p) (S q) (by
        obtain ⟨_, _, _, hi₃, _, hi₅⟩ := free_ne_anchors hi
        exact injective_five hi₅.symm (by decide) hp₆.symm hq₆.symm
          hi₃ (hSi p).symm (hSi q).symm hp₄.symm hq₄.symm hpq'))
    exact two_small_false hlp hlq hRight hsub
  · rw [hc] at hlp hlq
    have hsub : 93 / 2000 ≤ minTriangleArea ![(1, 1), (f, 1), (b, 0), P (S p), P (S q)] :=
      hm.trans (Heilbronn.Nine.OppositeCorners.min_sub P 1 5 3 (S p) (S q)
        (injective_five (by decide) (by decide) hp₂.symm hq₂.symm
          (by decide) hp₆.symm hq₆.symm hp₄.symm hq₄.symm hpq'))
    exact two_small_false hlp hlq hLeft hsub

private theorem mixed_lower_A_central_upper_excluded {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hu : ∀ j ∈ upper (c2Config h b d f W X Y Z), CellII h f (c2Config h b d f W X Y Z j))
    (hl : ∃ i ∈ lower (c2Config h b d f W X Y Z), CellI b d (swapPt (c2Config h b d f W X Y Z i))) :
    False := by
  let P := c2Config h b d f W X Y Z
  let T := c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
    (transposeC2.apply Y) (transposeC2.apply Z)
  obtain ⟨hAT, hCT, hET, _⟩ := transpose_setting hA hC
  refine mixed_upper_A_central_lower_excluded hAT hCT (by rwa [hET]) ?_ ?_
  · obtain ⟨i, hi, hI⟩ := hl
    obtain ⟨hiF, hiT⟩ : 6 ≤ i.val ∧ (P i).2 < (P i).1 := by simpa [lower] using hi
    have e : T i = transposeC2.apply (P i) := transpose_free hiF
    refine ⟨i, ?_, ?_⟩
    · change i ∈ upper T
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e]
      exact ⟨hiF, hiT⟩
    · change CellI b d (T i)
      rw [e]
      exact hI
  · intro i hi
    obtain ⟨hiF, hiT⟩ : 6 ≤ i.val ∧ (T i).2 < (T i).1 := by simpa [lower] using hi
    have e : T i = transposeC2.apply (P i) := transpose_free hiF
    rw [e] at hiT
    have hUp : i ∈ upper P := by
      simpa [upper] using (And.intro hiF hiT : 6 ≤ i.val ∧ (P i).1 < (P i).2)
    change CellII h f (swapPt (T i))
    rw [e]
    exact hu i hUp

private theorem mixed_upper_central_lower_excluded {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hu : ∃ i ∈ upper (c2Config h b d f W X Y Z),
      CellI h f (c2Config h b d f W X Y Z i) ∨ CellIII h f (c2Config h b d f W X Y Z i))
    (hl : ∀ j ∈ lower (c2Config h b d f W X Y Z), CellII b d (swapPt (c2Config h b d f W X Y Z j))) :
    False := by
  let P := c2Config h b d f W X Y Z
  let T := c2Config (1 - d) (1 - f) (1 - h) (1 - b) (halfTurnC2.apply W)
    (halfTurnC2.apply X) (halfTurnC2.apply Y) (halfTurnC2.apply Z)
  obtain ⟨i, hi, hI | hIII⟩ := hu
  · exact mixed_upper_A_central_lower_excluded hA hC hm ⟨i, hi, hI⟩ hl
  obtain ⟨hAT, hCT, hET, _⟩ := half_turn_setting hA hC
  refine mixed_lower_A_central_upper_excluded hAT hCT (by rwa [hET]) ?_ ?_
  · intro j hj
    obtain ⟨hjF, hjT⟩ : 6 ≤ j.val ∧ (T j).1 < (T j).2 := by simpa [upper] using hj
    have e : T j = halfTurnC2.apply (P j) := half_turn_free hjF
    rw [e] at hjT
    change 1 - (P j).1 < 1 - (P j).2 at hjT
    have hLow : j ∈ lower P := by
      simpa [lower] using And.intro hjF (show (P j).2 < (P j).1 by linarith only [hjT])
    change CellII (1 - d) (1 - b) (T j)
    rw [e]
    exact (rho_symmetry b d (swapPt (P j)) (P j) (P j)).2.2.2.2.2.2.1.1 (hl j hLow)
  · obtain ⟨hiF, hiT⟩ : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hi
    have e : T i = halfTurnC2.apply (P i) := half_turn_free hiF
    refine ⟨i, ?_, ?_⟩
    · change i ∈ lower T
      simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e]
      refine ⟨hiF, ?_⟩
      change 1 - (P i).2 < 1 - (P i).1
      linarith only [hiT]
    · change CellI (1 - f) (1 - h) (swapPt (T i))
      rw [e]
      exact (rho_symmetry h f (P i) (P i) (P i)).2.2.2.2.2.1.1 hIII

/-- A mixed half and a central half cannot reach the ten-point threshold,
for either occupied corner and either choice of the mixed half. -/
theorem mixed_central_excluded {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hcase : let P := c2Config h b d f W X Y Z
      ((∃ i ∈ upper P, CellI h f (P i) ∨ CellIII h f (P i)) ∧
        (∀ j ∈ lower P, CellII b d (swapPt (P j)))) ∨
      ((∀ j ∈ upper P, CellII h f (P j)) ∧
        (∃ i ∈ lower P, CellI b d (swapPt (P i)) ∨ CellIII b d (swapPt (P i))))) :
    False := by
  let P := c2Config h b d f W X Y Z
  let T := c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
    (transposeC2.apply Y) (transposeC2.apply Z)
  dsimp only at hcase
  rcases hcase with ⟨hu, hl⟩ | ⟨hu, hl⟩
  · exact mixed_upper_central_lower_excluded hA hC hm hu hl
  obtain ⟨hAT, hCT, hET, _⟩ := transpose_setting hA hC
  refine mixed_upper_central_lower_excluded hAT hCT (by rwa [hET]) ?_ ?_
  · obtain ⟨i, hi, hI⟩ := hl
    obtain ⟨hiF, hiT⟩ : 6 ≤ i.val ∧ (P i).2 < (P i).1 := by simpa [lower] using hi
    have e : T i = transposeC2.apply (P i) := transpose_free hiF
    refine ⟨i, ?_, ?_⟩
    · change i ∈ upper T
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [e]
      exact ⟨hiF, hiT⟩
    · change CellI b d (T i) ∨ CellIII b d (T i)
      rw [e]
      exact hI
  · intro i hi
    obtain ⟨hiF, hiT⟩ : 6 ≤ i.val ∧ (T i).2 < (T i).1 := by simpa [lower] using hi
    have e : T i = transposeC2.apply (P i) := transpose_free hiF
    rw [e] at hiT
    have hUp : i ∈ upper P := by
      simpa [upper] using (And.intro hiF hiT : 6 ≤ i.val ∧ (P i).1 < (P i).2)
    change CellII h f (swapPt (T i))
    rw [e]
    exact hu i hUp

end Heilbronn.Ten.OppositeCorners
