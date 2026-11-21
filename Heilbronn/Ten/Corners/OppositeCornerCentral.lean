module

public import Heilbronn.Ten.Corners.OppositeCornerCrossBounds
public import Heilbronn.Ten.Corners.OppositeCornerCuts
public import Heilbronn.Ten.Corners.OppositeCornerSymmetries

/-!
# Exclusion when all four free points are central

Sections 7–9 of `n10/hand/OPPOSITE_CORNERS.md`. A corner triangle has a
pair of free points. Their diagonal halves determine whether the same-half
or cross-pair argument applies.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OppositeCorners

open Heilbronn.Nine.OppositeCorners

private abbrev σ : ℝ := 93 / 1000

private theorem free_area {P : Fin 10 → Point} (hm : σ / 2 ≤ minTriangleArea P)
    {a b i : Fin 10} (ha : a.val < 6) (hb : b.val < 6) (hab : a ≠ b) (hi : 6 ≤ i.val) :
    σ ≤ |sarea (P a) (P b) (P i)| := by
  exact abs_sarea_ge hm a b i hab (by rintro rfl; omega) (by rintro rfl; omega)

private theorem pair_area {P : Fin 10 → Point} (hm : σ / 2 ≤ minTriangleArea P)
    {a i j : Fin 10} (ha : a.val < 6) (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j) :
    σ ≤ |sarea (P a) (P i) (P j)| := by
  exact abs_sarea_ge hm a i j (by rintro rfl; omega) hij (by rintro rfl; omega)

private theorem corner_clearance {h b d f : ℝ} {W X Y Z : Point}
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i : Fin 10} (hi : 6 ≤ i.val)
    (hT : InTriangle (c2Config h b d f W X Y Z i) (0, 0) (b, 0) (0, h)) :
    let P := c2Config h b d f W X Y Z i
    h * P.1 + b * P.2 ≤ h * b - σ := by
  dsimp only
  let P := c2Config h b d f W X Y Z i
  have ha : σ ≤ |sarea (b, 0) (0, h) P| :=
    free_area hm (a := 3) (b := 2) (by decide) (by decide) (by decide) hi
  have hb := ge_of_abs_ge ha hT.2.1.le
  unfold sarea at hb
  nlinarith only [hb]

private theorem upper_clearance {h b d f : ℝ} {W X Y Z : Point}
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i : Fin 10} (hi : 6 ≤ i.val)
    (hT : (c2Config h b d f W X Y Z i).1 < (c2Config h b d f W X Y Z i).2)
    (hc : CellII h f (c2Config h b d f W X Y Z i)) :
    let P := c2Config h b d f W X Y Z i
    σ ≤ P.2 - P.1 ∧ σ ≤ P.1 - f * P.2 ∧ σ ≤ h * (1 - P.1) - (P.2 - P.1) := by
  dsimp only
  let P := c2Config h b d f W X Y Z i
  have hD : σ ≤ |sarea (0, 0) (1, 1) P| :=
    free_area hm (a := 0) (b := 1) (by decide) (by decide) (by decide) hi
  have hAF : σ ≤ |sarea (0, 0) (f, 1) P| :=
    free_area hm (a := 0) (b := 5) (by decide) (by decide) (by decide) hi
  have hEH : σ ≤ |sarea (1, 1) (0, h) P| :=
    free_area hm (a := 1) (b := 2) (by decide) (by decide) (by decide) hi
  have hd := ge_of_abs_ge hD (show 0 ≤ sarea (0, 0) (1, 1) P by simpa [sarea] using hT.le)
  have hL := le_neg_of_abs_ge hAF hc.1.le
  have hK := ge_of_abs_ge hEH hc.2.1.le
  unfold sarea at hd hL hK
  exact ⟨by linarith only [hd], by linarith only [hL], by nlinarith only [hK]⟩

private theorem lower_clearance {h b d f : ℝ} {W X Y Z : Point}
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i : Fin 10} (hi : 6 ≤ i.val)
    (hT : (c2Config h b d f W X Y Z i).2 < (c2Config h b d f W X Y Z i).1)
    (hc : CellII b d (swapPt (c2Config h b d f W X Y Z i))) :
    let P := c2Config h b d f W X Y Z i
    σ ≤ P.1 - P.2 ∧ σ ≤ P.2 - d * P.1 ∧ σ ≤ b * (1 - P.2) - (P.1 - P.2) := by
  dsimp only
  let P := c2Config h b d f W X Y Z i
  have hD : σ ≤ |sarea (1, 1) (0, 0) P| :=
    free_area hm (a := 1) (b := 0) (by decide) (by decide) (by decide) hi
  have hAD : σ ≤ |sarea (0, 0) (1, d) P| :=
    free_area hm (a := 0) (b := 4) (by decide) (by decide) (by decide) hi
  have hEB : σ ≤ |sarea (1, 1) (b, 0) P| :=
    free_area hm (a := 1) (b := 3) (by decide) (by decide) (by decide) hi
  have hd := ge_of_abs_ge hD (show 0 ≤ sarea (1, 1) (0, 0) P by unfold sarea; linarith only [hT])
  have hL : 0 ≤ sarea (0, 0) (1, d) P := by
    have he : sarea (0, 0) (1, d) P = -lineL d (swapPt P) := by simp only [lineL, swapPt, sarea]; ring
    rw [he]
    exact neg_nonneg.mpr hc.1.le
  have hK : sarea (1, 1) (b, 0) P ≤ 0 := by
    have he : sarea (1, 1) (b, 0) P = -lineK b (swapPt P) := by simp only [lineK, swapPt, sarea]; ring
    rw [he]
    exact neg_nonpos.mpr hc.2.1.le
  have hL' := ge_of_abs_ge hAD hL
  have hK' := le_neg_of_abs_ge hEB hK
  unfold sarea at hd hL' hK'
  exact ⟨by linarith only [hd], by linarith only [hL'], by nlinarith only [hK']⟩

private theorem positive_x {b h : ℝ} {X : Point} (hh : 0 < h)
    (ht : InTriangle X (0, 0) (b, 0) (0, h)) : 0 < X.1 := by
  have h : 0 < h * X.1 := by simpa [sarea] using ht.2.2
  exact pos_of_mul_pos_right h hh.le

private theorem same_upper_false {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hh : h ≤ 89 / 100) (hb : b ≤ 89 / 100) (hf : 11 / 100 ≤ f)
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i j : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j)
    (hI : (c2Config h b d f W X Y Z i).1 < (c2Config h b d f W X Y Z i).2)
    (hJ : (c2Config h b d f W X Y Z j).1 < (c2Config h b d f W X Y Z j).2)
    (hiC : CellII h f (c2Config h b d f W X Y Z i))
    (hjC : CellII h f (c2Config h b d f W X Y Z j))
    (hiT : InTriangle (c2Config h b d f W X Y Z i) (0, 0) (b, 0) (0, h))
    (hjT : InTriangle (c2Config h b d f W X Y Z j) (0, 0) (b, 0) (0, h)) : False := by
  let P := c2Config h b d f W X Y Z i
  let Q := c2Config h b d f W X Y Z j
  obtain ⟨hiD, hiF, _⟩ := upper_clearance hm hi hI hiC
  obtain ⟨hjD, hjF, _⟩ := upper_clearance hm hj hJ hjC
  have hiH := corner_clearance hm hi hiT
  have hjH := corner_clearance hm hj hjT
  have hAab : σ ≤ |sarea (0, 0) P Q| := pair_area hm (a := 0) (by decide) hi hj hij
  have hHab : σ ≤ |sarea (0, h) P Q| := pair_area hm (a := 2) (by decide) hi hj hij
  have hhh : 0 < h := hA.1.trans_le hA.2.1
  have hbb : 0 < b := hA.2.2.2.1.trans_le hA.2.2.2.2.1
  apply same_half_AHB_false hhh hbb hh hb hf (positive_x hhh hiT) (positive_x hhh hjT)
    (by dsimp [σ] at hiD; linarith only [hiD]) (by dsimp [σ] at hjD; linarith only [hjD])
    hiH hjH hiF hjF
  · simpa [sarea] using hAab
  · rw [show P.1 * Q.2 - P.2 * Q.1 + h * (Q.1 - P.1) = sarea (0, h) P Q by unfold sarea; ring]
    exact hHab

private theorem anchor_A_negative {P Q : Point} (hPt : 0 < P.1) (hP : P.1 < P.2)
    (hQ : Q.2 < Q.1) (hQy : 0 ≤ Q.2) : sarea (0, 0) P Q < 0 := by
  have a := mul_lt_mul_of_pos_left hQ hPt
  have b := mul_le_mul_of_nonneg_right hP.le (hQy.trans hQ.le)
  unfold sarea
  nlinarith only [a, b]

private theorem corner_line_not_all_negative {P Q : Point} {h b : ℝ}
    (hT : InTriangle P (0, 0) (b, 0) (0, h))
    (hA : sarea (0, 0) P Q < 0) (hH : sarea (0, h) P Q < 0) (hB : sarea (b, 0) P Q < 0) : False := by
  have he : sarea (b, 0) (0, h) P * sarea (0, 0) P Q +
      sarea (0, h) (0, 0) P * sarea (b, 0) P Q +
      sarea (0, 0) (b, 0) P * sarea (0, h) P Q = 0 := by unfold sarea; ring
  nlinarith only [he, mul_neg_of_pos_of_neg hT.2.1 hA,
    mul_neg_of_pos_of_neg hT.2.2 hB, mul_neg_of_pos_of_neg hT.1 hH]

private theorem ordered_cross_false {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hh₀ : 2 / 3 < h) (hh₁ : h ≤ 89 / 100) (hb₁ : b ≤ 89 / 100)
    (hf₀ : 11 / 100 ≤ f) (hf₁ : f ≤ 307 / 1000)
    (hd₀ : 11 / 100 ≤ d) (hd₁ : d ≤ 307 / 1000)
    (hprod : 1521 / 2500 ≤ h * (1 - f))
    (hm : σ / 2 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    {i j : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j)
    (hI : (c2Config h b d f W X Y Z i).1 < (c2Config h b d f W X Y Z i).2)
    (hJ : (c2Config h b d f W X Y Z j).2 < (c2Config h b d f W X Y Z j).1)
    (hiC : CellII h f (c2Config h b d f W X Y Z i))
    (hjC : CellII b d (swapPt (c2Config h b d f W X Y Z j)))
    (hiT : InTriangle (c2Config h b d f W X Y Z i) (0, 0) (b, 0) (0, h))
    (hjT : InTriangle (c2Config h b d f W X Y Z j) (0, 0) (b, 0) (0, h))
    (hH : sarea (0, h) (c2Config h b d f W X Y Z i) (c2Config h b d f W X Y Z j) < 0)
    (hB : 0 < sarea (b, 0) (c2Config h b d f W X Y Z i) (c2Config h b d f W X Y Z j)) : False := by
  let P := c2Config h b d f W X Y Z i
  let Q := c2Config h b d f W X Y Z j
  have hP := square_of_isC2 hC2 i
  have hQ := square_of_isC2 hC2 j
  obtain ⟨hiD, hiF, _⟩ := upper_clearance hm hi hI hiC
  obtain ⟨hjD, hjD', _⟩ := lower_clearance hm hj hJ hjC
  have hhh : 0 < h := hA.1.trans_le hA.2.1
  have hbb : 0 < b := hA.2.2.2.1.trans_le hA.2.2.2.2.1
  have hff : 0 < f := hA.2.2.2.1
  have hdd₁ : d ≤ 1 := hA.2.1.trans hA.2.2.1.le
  have hff₁ : f ≤ 1 := hA.2.2.2.2.1.trans hA.2.2.2.2.2.le
  have hpiD : σ ≤ P.2 - d * P.1 := by
    nlinarith only [hiD, mul_nonneg hP.1 (sub_nonneg.mpr hdd₁)]
  have hqF : σ ≤ Q.1 - f * Q.2 := by
    nlinarith only [hjD, mul_nonneg hQ.2.2.1 (sub_nonneg.mpr hff₁)]
  have hAa : σ ≤ |sarea (0, 0) P Q| := pair_area hm (a := 0) (by decide) hi hj hij
  have hFa : σ ≤ |sarea (f, 1) P Q| := pair_area hm (a := 5) (by decide) hi hj hij
  have hAN := anchor_A_negative (positive_x hhh hiT) hI hJ hQ.2.2.1
  have hF : 0 < sarea (f, 1) P Q := by
    by_contra! hFn
    apply cross_same_negative_false hf₀ (by linarith only [hf₁]) hd₀ (by linarith only [hd₁])
      (corner_sum_le hhh hbb hh₁ hb₁ hP.1 hP.2.2.1 (corner_clearance hm hi hiT))
      (corner_sum_le hhh hbb hh₁ hb₁ hQ.1 hQ.2.2.1 (corner_clearance hm hj hjT))
      hiF hqF hpiD hjD'
    · rwa [abs_of_neg hAN] at hAa
    · rwa [abs_of_nonpos hFn] at hFa
  have h1 : 0 < sarea (0, h) Q P := by rw [sarea_swap₂₃]; exact neg_pos.mpr hH
  have h2B : 0 < sarea Q (b, 0) P := by rw [← sarea_cycle]; exact hB
  have h2F : 0 < sarea Q (f, 1) P := by rw [← sarea_cycle]; exact hF
  have h3F : 0 < sarea (f, 1) (0, h) P := by
    rw [sarea_swap₁₂]
    exact neg_pos.mpr hiC.2.2
  have ha1 : σ ≤ |sarea (0, h) Q P| := pair_area hm (a := 2) (by decide) hj hi hij.symm
  have ha2B : σ ≤ |sarea Q (b, 0) P| := by
    rw [← sarea_cycle]
    exact pair_area hm (a := 3) (by decide) hi hj hij
  have ha2F : σ ≤ |sarea Q (f, 1) P| := by
    rw [← sarea_cycle]
    exact hFa
  have ha3B : σ ≤ |sarea (b, 0) (0, h) P| :=
    free_area hm (a := 3) (b := 2) (by decide) (by decide) (by decide) hi
  have ha3F : σ ≤ |sarea (f, 1) (0, h) P| :=
    free_area hm (a := 5) (b := 2) (by decide) (by decide) (by decide) hi
  have hBclear := three_le_of_inTriangle ⟨h1, h2B, hiT.2.1⟩ ha1 ha2B ha3B
  have hFclear := three_le_of_inTriangle ⟨h1, h2F, h3F⟩ ha1 ha2F ha3F
  have eB : sarea (0, h) Q (b, 0) = h * b - h * Q.1 - b * Q.2 := by
    unfold sarea
    ring
  have eF : sarea (0, h) Q (f, 1) = f * h - f * Q.2 + (1 - h) * Q.1 := by
    unfold sarea
    ring
  rw [eB] at hBclear
  rw [eF] at hFclear
  exact cross_wedge_false hh₀ hh₁ hbb hb₁ hff.le hf₁ hd₀ hprod hQ.1
    (by dsimp [σ] at hjD'; linarith only [hjD']) hBclear hFclear

private theorem central_offsets_top {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hc : ∀ i : Fin 10, 6 ≤ i.val → CentralInC2 h b d f (c2Config h b d f W X Y Z i)) :
    2 / 3 < h ∧ f ≤ 307 / 1000 ∧ 1521 / 2500 ≤ h * (1 - f) := by
  let P := c2Config h b d f W X Y Z
  obtain ⟨i, j, _, hi, hj, hiS, hjS, hTop⟩ := c2_upper_pair hC2 hm
  obtain ⟨hd, hdh, hh, hf, hfb, hb⟩ := hA
  have top {i : Fin 10} (hi : i ∈ upper P) : CellII h f (P i) := by
    obtain ⟨hiF, hiO⟩ : 6 ≤ i.val ∧ (P i).1 < (P i).2 := by simpa [upper] using hi
    rcases hc i hiF with h | h
    · exact h.2
    · exact (h.1.asymm hiO).elim
  obtain ⟨hh₀, hf₀⟩ := central_offset_bounds (hd.trans_le hdh) hh hf (hfb.trans_lt hb)
    hiS hjS hTop (top hi) (top hj)
  have hp := (central_separation (hd.trans_le hdh) hh hf (hfb.trans_lt hb)
    hiS hjS hTop (top hi) (top hj)).1
  exact ⟨by linarith only [hh₀], by linarith only [hf₀], by nlinarith only [hp]⟩

private theorem left_corner_false {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hc : ∀ i : Fin 10, 6 ≤ i.val → CentralInC2 h b d f (c2Config h b d f W X Y Z i))
    {i j : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j)
    (hiT : InTriangle (c2Config h b d f W X Y Z i) (0, 0) (b, 0) (0, h))
    (hjT : InTriangle (c2Config h b d f W X Y Z j) (0, 0) (b, 0) (0, h)) : False := by
  let P := c2Config h b d f W X Y Z
  let T := c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
    (transposeC2.apply Y) (transposeC2.apply Z)
  obtain ⟨hAT, hCT, hET, hCellsT⟩ := transpose_setting hA hC2
  have hmT : 93 / 2000 ≤ minTriangleArea T := by rwa [show minTriangleArea T = minTriangleArea P from hET]
  have hm' : σ / 2 ≤ minTriangleArea P := by dsimp [σ]; linarith only [hm]
  have hmT' : σ / 2 ≤ minTriangleArea T := by dsimp [σ]; linarith only [hmT]
  obtain ⟨hh, hb, hf, hd⟩ := c2_contact_bounds hA hC2 hm
  have hf₀ : 11 / 100 < f := by linarith only [hf]
  have hd₀ : 11 / 100 < d := by linarith only [hd]
  have cornerT {k : Fin 10} (hk : 6 ≤ k.val)
      (hkT : InTriangle (P k) (0, 0) (b, 0) (0, h)) :
      InTriangle (T k) (0, 0) (h, 0) (0, b) := by
    change InTriangle (c2Config b h f d (transposeC2.apply W) (transposeC2.apply X)
      (transposeC2.apply Y) (transposeC2.apply Z) k) (0, 0) (h, 0) (0, b)
    rw [transpose_free hk]
    exact transpose_corner hkT
  have upperT {k : Fin 10} (hk : 6 ≤ k.val) (hK : (P k).2 < (P k).1 ∧ CellII b d (swapPt (P k))) :
      (T k).1 < (T k).2 ∧ CellII b d (T k) := by
    have e : T k = transposeC2.apply (P k) := transpose_free hk
    rw [e]
    exact hK
  have lowerT {k : Fin 10} (hk : 6 ≤ k.val) (hK : (P k).1 < (P k).2 ∧ CellII h f (P k)) :
      (T k).2 < (T k).1 ∧ CellII h f (swapPt (T k)) := by
    have e : T k = transposeC2.apply (P k) := transpose_free hk
    rw [e]
    exact hK
  have cross {i j : Fin 10} (hi : 6 ≤ i.val) (hj : 6 ≤ j.val) (hij : i ≠ j)
      (hiU : (P i).1 < (P i).2 ∧ CellII h f (P i))
      (hjL : (P j).2 < (P j).1 ∧ CellII b d (swapPt (P j)))
      (hiT : InTriangle (P i) (0, 0) (b, 0) (0, h))
      (hjT : InTriangle (P j) (0, 0) (b, 0) (0, h)) : False := by
    obtain ⟨hh₀, hf₁, hprodH⟩ := central_offsets_top hA hC2 hm hc
    obtain ⟨hb₀, hd₁, hprodB⟩ := central_offsets_top hAT hCT hmT (fun k hk => hCellsT k hk (hc k hk))
    obtain ⟨_, piAF, piEH⟩ := upper_clearance hm' hi hiU.1 hiU.2
    obtain ⟨_, pjAD, pjEB⟩ := lower_clearance hm' hj hjL.1 hjL.2
    have aH : σ ≤ |sarea (0, h) (P i) (P j)| := pair_area hm' (a := 2) (by decide) hi hj hij
    have aB : σ ≤ |sarea (b, 0) (P i) (P j)| := pair_area hm' (a := 3) (by decide) hi hj hij
    have aF : σ ≤ |sarea (f, 1) (P i) (P j)| := pair_area hm' (a := 5) (by decide) hi hj hij
    have aD : σ ≤ |sarea (1, d) (P i) (P j)| := pair_area hm' (a := 4) (by decide) hi hj hij
    have pIn := square_of_isC2 hC2 i
    have qIn := square_of_isC2 hC2 j
    have hSign := (central_cross_corner_signs (by linarith only [hh₀]) hh (by linarith only [hb₀]) hb
      hf₀ (by linarith only [hf₁]) hd₀ (by linarith only [hd₁]) pIn qIn
      hiU.1 hjL.1 piAF piEH pjAD pjEB aH aB aF aD).1
    have hAN := anchor_A_negative (positive_x (hA.1.trans_le hA.2.1) hiT) hiU.1 hjL.1 qIn.2.2.1
    have hs : 0 < σ := by norm_num
    rcases hSign with hH | hB
    · have hB' : 0 < sarea (b, 0) (P i) (P j) := by
        by_contra! hn
        exact corner_line_not_all_negative hiT hAN hH
          (lt_of_le_of_ne hn (ne_zero_of_abs_ge hs aB))
      exact ordered_cross_false hA hC2 hh₀ hh.le hb.le hf₀.le hf₁ hd₀.le hd₁ hprodH
        hm' hi hj hij hiU.1 hjL.1 hiU.2 hjL.2 hiT hjT hH hB'
    · have hH' : 0 < sarea (0, h) (P i) (P j) := by
        by_contra! hn
        exact corner_line_not_all_negative hiT hAN (lt_of_le_of_ne hn (ne_zero_of_abs_ge hs aH)) hB
      have ei : T i = transposeC2.apply (P i) := transpose_free hi
      have ej : T j = transposeC2.apply (P j) := transpose_free hj
      have eH : sarea (0, b) (T j) (T i) = sarea (b, 0) (P i) (P j) := by
        rw [ei, ej]
        simp [transposeC2, SquareSymmetry.apply, sarea]
        ring
      have eB : sarea (h, 0) (T j) (T i) = sarea (0, h) (P i) (P j) := by
        rw [ei, ej]
        simp [transposeC2, SquareSymmetry.apply, sarea]
        ring
      exact ordered_cross_false hAT hCT hb₀ hb.le hh.le hd₀.le hd₁ hf₀.le hf₁ hprodB
        hmT' hj hi hij.symm (upperT hj hjL).1 (lowerT hi hiU).1 (upperT hj hjL).2
        (lowerT hi hiU).2 (cornerT hj hjT) (cornerT hi hiT) (eH.trans_lt hB) (hH'.trans_eq eB.symm)
  rcases hc i hi with hiU | hiL <;> rcases hc j hj with hjU | hjL
  · exact same_upper_false hA hh.le hb.le hf₀.le hm' hi hj hij
      hiU.1 hjU.1 hiU.2 hjU.2 hiT hjT
  · exact cross hi hj hij hiU hjL hiT hjT
  · exact cross hj hi hij.symm hjU hiL hjT hiT
  · exact same_upper_false hAT hb.le hh.le hd₀.le hmT' hi hj hij
      (upperT hi hiL).1 (upperT hj hjL).1 (upperT hi hiL).2 (upperT hj hjL).2
      (cornerT hi hiT) (cornerT hj hjT)

/-- A normalized C2 configuration in which every free point is central
has some triangle of area less than `93/2000`. -/
theorem all_central_excluded {h b d f : ℝ} {W X Y Z : Point}
    (hA : C1Anchors h b d f) (hC2 : IsC2 (c2Config h b d f W X Y Z))
    (hm : 93 / 2000 ≤ minTriangleArea (c2Config h b d f W X Y Z))
    (hc : ∀ i : Fin 10, 6 ≤ i.val → CentralInC2 h b d f (c2Config h b d f W X Y Z i)) : False := by
  obtain ⟨i, j, hij, hi, hj, hp | hp⟩ := central_corner_pair hA hC2 hm hc
  · exact left_corner_false hA hC2 hm hc hi hj hij hp.1 hp.2
  · obtain ⟨hAT, hCT, hET, hCellsT⟩ := half_turn_setting hA hC2
    refine left_corner_false hAT hCT (by rwa [hET]) (fun k hk => hCellsT k hk (hc k hk))
      hi hj hij ?_ ?_
    · rw [half_turn_free hi]
      exact half_turn_corner hp.1
    · rw [half_turn_free hj]
      exact half_turn_corner hp.2

end Heilbronn.Ten.OppositeCorners
