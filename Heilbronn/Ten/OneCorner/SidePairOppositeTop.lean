module

public import Heilbronn.Ten.OneCorner.TopPair.Geometry

/-!
# A side pair, the opposite cap, and the top cap

The side supports in `n10/hand/C1_SIDE_PAIR_OPPOSITE_TOP.md` narrow the
anchor intervals. The two actual side points then constrain the top
point to a rectangle whose area from DF is below the threshold.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

open Nine.SixBoundary (transpose)

local notation "s" => (93 / 1000 : ℝ)

private def sideCost (d c : ℝ) : ℝ := d * c * (1 - c) - s * (1 + 2 * c)

private theorem sideCost_antitone {d c c' : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 907 / 1000)
    (hc : 43 / 100 ≤ c) (hcc : c ≤ c') : sideCost d c' ≤ sideCost d c := by
  have hm := mul_nonneg hd (show 0 ≤ c + c' - 86 / 100 by linarith only [hc, hcc])
  have hf : 0 ≤ d * (c + c' - 1) + 2 * s := by
    nlinarith only [hm, hd₁]
  unfold sideCost
  nlinarith only [mul_nonneg (sub_nonneg.mpr hcc) hf]

/-- The two occupied side caps constrain the anchors before any top point is used. -/
theorem narrow_side_anchors {h c d f : ℝ} (hA : C1Anchors h c d f)
    (hd₀ : 347 / 500 < d) (hd₁ : d ≤ 907 / 1000)
    (hr : s * (1 + 2 * c) ≤ d * c * (1 - c))
    (hl : s ≤ f * h * (1 - h)) :
    71 / 100 < d ∧ h < 79 / 100 ∧ 45 / 100 < f ∧ c < 56 / 100 := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hpos : 0 < h := hd.trans_le hdh
  have hc₀ : 0 < c := hf.trans_le hfc
  have hd' : d < 1 := hdh.trans_lt hh
  have hdprod : 0 < d * (1 - d) := mul_pos hd (sub_pos.mpr hd')
  have hle : s ≤ c * (d * (1 - d)) := by
    have hp := mul_nonneg (sub_nonneg.mpr hdh) (show 0 ≤ h + d - 1 by linarith only [hdh, hd₀])
    have hge : h * (1 - h) ≤ d * (1 - d) := by nlinarith only [hp]
    have hl' := hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfc hpos.le) (sub_nonneg.mpr hh.le))
    exact hl'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hge hc₀.le])
  let v := s / (d * (1 - d))
  have hvc : v ≤ c := (div_le_iff₀ hdprod).2 hle
  have hv : 43 / 100 ≤ v := by
    have hm := mul_nonneg (sub_nonneg.mpr hd₀.le) (show 0 ≤ d + 347 / 500 - 1 by linarith only [hd₀])
    have hcap : d * (1 - d) ≤ (347 / 500 : ℝ) * (1 - 347 / 500) := by nlinarith only [hm]
    have h := div_le_div_of_nonneg_left (by norm_num : 0 ≤ s) hdprod hcap
    exact (by norm_num : (43 / 100 : ℝ) ≤ s / ((347 / 500) * (1 - 347 / 500))).trans h
  have hg : 0 ≤ sideCost d v :=
    (sub_nonneg.mpr hr).trans (sideCost_antitone hd.le hd₁ hv hvc)
  have hpoly : 1000 * d^3 - 1000 * d^2 - 186 * d + 279 ≤ 0 := by
    have he : sideCost d v * (d * (1 - d)^2) =
        -(93 / 1000000) * (1000 * d^3 - 1000 * d^2 - 186 * d + 279) := by
      unfold sideCost
      dsimp only [v]
      have clear (τ d : ℝ) (hd₀ : d ≠ 0) (hd₁ : 1 - d ≠ 0) :
          (d * (τ / (d * (1 - d))) * (1 - τ / (d * (1 - d))) -
            τ * (1 + 2 * (τ / (d * (1 - d))))) * (d * (1 - d)^2) =
            -τ * (d^3 - d^2 - 2 * τ * d + 3 * τ) := by field_simp; ring
      rw [clear s d hd.ne' (sub_pos.mpr hd').ne']
      ring
    have hp := mul_nonneg hg (show 0 ≤ d * (1 - d)^2 by positivity)
    rw [he] at hp
    linarith only [hp]
  have hDlo : 71 / 100 < d := by
    by_contra! hn
    let z := 71 / 100 - d
    have hz : 0 ≤ z := sub_nonneg.mpr hn
    have hz₁ : z ≤ 2 / 125 := by dsimp [z]; linarith only [hd₀]
    have hq := mul_nonneg (sq_nonneg z) (show 0 ≤ 1130 - 1000 * z by linarith only [hz₁])
    dsimp [z] at *
    nlinarith only [hpoly, hz, hq]
  have hDhi : d < 79 / 100 := by
    by_contra! hn
    let z := d - 79 / 100
    have hz : 0 ≤ z := sub_nonneg.mpr hn
    have hq := mul_nonneg hz (sq_nonneg z)
    dsimp [z] at *
    nlinarith only [hpoly, hz, hq, sq_nonneg (d - 79 / 100)]
  have hChi : c < 56 / 100 := by
    by_contra! hn
    have hg₀ : sideCost d c ≤ sideCost (79 / 100) c := by
      unfold sideCost
      nlinarith only [mul_le_mul_of_nonneg_right hDhi.le (mul_nonneg hc₀.le (sub_nonneg.mpr hc.le))]
    have hg₁ := sideCost_antitone (show 0 ≤ (79 / 100 : ℝ) by norm_num) (by norm_num)
      (show (43 / 100 : ℝ) ≤ 56 / 100 by norm_num) hn
    have hh := (sub_nonneg.mpr hr).trans (hg₀.trans hg₁)
    norm_num [sideCost] at hh
  have hHhi : h < 79 / 100 := by
    by_contra! hn
    have hm := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ h + 79 / 100 - 1 by linarith only [hn])
    have hh' : h * (1 - h) ≤ (79 / 100 : ℝ) * (1 - 79 / 100) := by nlinarith only [hm]
    have hh'' := mul_le_mul (hfc.trans hChi.le) hh' (mul_nonneg hpos.le (sub_nonneg.mpr hh.le))
      (by norm_num : (0 : ℝ) ≤ 56 / 100)
    norm_num at hh''
    linarith only [hh'', hl]
  have hFlo : 45 / 100 < f := by
    by_contra! hn
    have hHlo := hDlo.trans_le hdh
    have hm := mul_nonneg (sub_nonneg.mpr hHlo.le) (show 0 ≤ h + 71 / 100 - 1 by linarith only [hHlo])
    have hh' : h * (1 - h) ≤ (71 / 100 : ℝ) * (1 - 71 / 100) := by nlinarith only [hm]
    have hh'' := mul_le_mul hn hh' (mul_nonneg hpos.le (sub_nonneg.mpr hh.le))
      (by norm_num : (0 : ℝ) ≤ 45 / 100)
    norm_num at hh''
    linarith only [hh'', hl]
  exact ⟨hDlo, hHhi, hFlo, hChi⟩

/-- The outer point of a right pair lies in the narrow right-side rectangle. -/
theorem right_outer_position {d c x y : ℝ} (hd : 0 < d) (hc : 45 / 100 ≤ c)
    (hd₁ : d ≤ 79 / 100) (hc₁ : c ≤ 56 / 100) (hy : 0 ≤ y)
    (hD : 3 * s ≤ d * (x - c) - (1 - c) * y) (hY : s ≤ c * y) :
    947 / 1000 < x ∧ 166 / 1000 < y := by
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 45 / 100).trans hc
  have hc₁' : 0 ≤ 1 - c := by linarith only [hc₁]
  have hxc : 0 ≤ x - c := by
    have hn := mul_nonneg hc₁' hy
    have hp : 0 < d * (x - c) := by linarith only [hD, hn]
    exact (pos_of_mul_pos_right hp hd.le).le
  constructor
  · by_contra! hn
    have hM := mul_le_mul_of_nonneg_right hD hc₀
    have hY' := mul_le_mul_of_nonneg_right hY hc₁'
    have hD' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd₁ hxc) hc₀
    have hx' := mul_le_mul_of_nonneg_left (sub_le_sub_right hn c) (show 0 ≤ (79 / 100) * c by positivity)
    have hp : s * (1 + 2 * c) ≤ (79 / 100) * c * (947 / 1000 - c) := by
      nlinarith only [hM, hY', hD', hx']
    have hw := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2 * s + (79 / 100) * (c + 45 / 100 - 947 / 1000) by
      linarith only [hc])
    nlinarith only [hp, hw]
  · by_contra! hn
    have hw := mul_le_mul hc₁ hn hy (by norm_num : (0 : ℝ) ≤ 56 / 100)
    linarith only [hw, hY]

/-- The opposite side point lies in the narrow left-side rectangle. -/
theorem left_position {h f x y : ℝ} (hh : 71 / 100 ≤ h) (hh₁ : h ≤ 79 / 100)
    (hf : f ≤ 56 / 100) (hF : 0 < f) (hx : 0 ≤ x)
    (hX : s ≤ h * x) (hY : s ≤ h * f * (y - h)) :
    117 / 1000 < x ∧ 943 / 1000 < y := by
  have hh₀ : 0 < h := (by norm_num : (0 : ℝ) < 71 / 100).trans_le hh
  have hyh : 0 ≤ y - h := by
    have hp := (by norm_num : (0 : ℝ) < s).trans_le hY
    exact (pos_of_mul_pos_right hp (mul_nonneg hh₀.le hF.le)).le
  constructor
  · by_contra! hn
    have hw := mul_le_mul hh₁ hn hx (by norm_num : (0 : ℝ) ≤ 79 / 100)
    linarith only [hw, hX]
  · by_contra! hn
    have hcap : s ≤ (56 / 100) * h * (943 / 1000 - h) := by
      have hw := mul_le_mul hf (sub_le_sub_right hn h) hyh (by norm_num : (0 : ℝ) ≤ 56 / 100)
      have hw' := mul_le_mul_of_nonneg_left hw hh₀.le
      nlinarith only [hw', hY]
    have ht := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h + 71 / 100 - 943 / 1000 by linarith only [hh])
    nlinarith only [hcap, ht]

private theorem top_in_small_rectangle {d f x y a b u v : ℝ}
    (hd : 71 / 100 ≤ d) (hd' : d ≤ 79 / 100) (hf : 45 / 100 ≤ f) (hf' : f ≤ 56 / 100)
    (hx : 947 / 1000 ≤ x) (hy : 166 / 1000 ≤ y) (ha : 117 / 1000 ≤ a) (hb : 943 / 1000 ≤ b)
    (huy : d ≤ v) (hux : f ≤ u) (hu₁ : u ≤ 1) (hv₁ : v ≤ 1)
    (hr : s ≤ (1 - x) * (v - d) + (d - y) * (1 - u))
    (hl : s ≤ (1 - b) * (u - f) + (f - a) * (1 - v)) :
    (1 - d) * u + (1 - f) * v - 1 + d * f < s := by
  have hu : u < 876 / 1000 := by
    by_contra! hn
    have hl₁ := mul_le_mul (show 1 - x ≤ 53 / 1000 by linarith only [hx])
      (show v - d ≤ 29 / 100 by linarith only [hv₁, hd]) (sub_nonneg.mpr huy) (by norm_num)
    have hl₂ := mul_le_mul (show d - y ≤ 624 / 1000 by linarith only [hd', hy])
      (show 1 - u ≤ 124 / 1000 by linarith only [hn]) (sub_nonneg.mpr hu₁) (by norm_num)
    linarith only [hr, hl₁, hl₂]
  have hv : v < 861 / 1000 := by
    by_contra! hn
    have hl₁ := mul_le_mul (show 1 - b ≤ 57 / 1000 by linarith only [hb])
      (show u - f ≤ 55 / 100 by linarith only [hu₁, hf]) (sub_nonneg.mpr hux) (by norm_num)
    have hl₂ := mul_le_mul (show f - a ≤ 443 / 1000 by linarith only [hf', ha])
      (show 1 - v ≤ 139 / 1000 by linarith only [hn]) (sub_nonneg.mpr hv₁) (by norm_num)
    linarith only [hl, hl₁, hl₂]
  have hChangeD := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hux)
  have hChangeF := mul_nonneg (sub_nonneg.mpr hf)
    (show 0 ≤ v - 71 / 100 by linarith only [huy, hd])
  have hU := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ (29 / 100 : ℝ) by norm_num)
  have hV := mul_le_mul_of_nonneg_left hv.le (show 0 ≤ (55 / 100 : ℝ) by norm_num)
  nlinarith only [hChangeD, hChangeF, hU, hV]

/-- Two right-cap points, a left-cap point, and a top-cap point cannot coexist. -/
theorem not_right_pair_left_top {h c d f : ℝ} {X : Fin 5 → Point}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j k l : Fin 5} (hij : i ≠ j)
    (hi : InCell h c d f (X i) .right) (hj : InCell h c d f (X j) .right)
    (hk : InCell h c d f (X k) .left) (hl : InCell h c d f (X l) .top) : False := by
  obtain ⟨p, q, hpq, _, _, hdR, hPop, _, hcost⟩ := right_pair hA hX hm hij hi hj
  have hp : InCell h c d f (X p) .right := by
    rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  obtain ⟨_, _, hdCap, _⟩ := exterior_anchor_bounds hA hm
  obtain ⟨hLS, hLH, _⟩ := left_cap_support hA hX hm k hk
  have hdLo : 347 / 500 < d := by
    have hroot : (433 / 250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith only [hdR, hroot]
  obtain ⟨hdlo, hhhi, hflo, hchi⟩ := narrow_side_anchors hA hdLo (by linarith only [hdCap]) hcost hLH
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hA : C1Anchors h c d f := ⟨hd, hdh, hh, hf, hfc, hc⟩
  let P := X p
  let L := X k
  let Q := X l
  have hP := hX p
  have hL := hX k
  have hQ := hX l
  have hpY := (coord_clearance hA hX hm p).2
  have hPpos : 3 * s ≤ d * (P.1 - c) - (1 - c) * P.2 := by unfold sarea at hPop; nlinarith only [hPop]
  have hdp := (right_point_coordinates hA hP hp).1
  have hkl := (right_point_coordinates (anchors_transpose hA) (unitSquare_transpose hL)
    (inCell_transpose hk)).1
  have hLx : L.1 < f := hkl
  obtain ⟨hpx, hpy⟩ := right_outer_position hd (hflo.le.trans hfc) (hdh.trans hhhi.le) hchi.le
    hP.2.2.1 hPpos hpY
  obtain ⟨hlx, hly⟩ := left_position (hdlo.le.trans hdh) hhhi.le (hfc.trans hchi.le) hf hL.1
    (coord_clearance hA hX hm k).1 hLS
  obtain ⟨hqu, hqv⟩ := TopPair.top_position hA hQ hl
  have hpq' := TopPair.different_cells hA hX hm (by decide : Cell.right ≠ .top) hp hl
  have hqk' := TopPair.different_cells hA hX hm (by decide : Cell.top ≠ .left) hl hk
  have hR := doubled_clearance hm 2 (freeIndex p) (freeIndex l) (anchor_ne_free _ (by decide) _)
    (freeIndex_ne hpq') (anchor_ne_free _ (by decide) _)
  have hS := doubled_clearance hm 3 (freeIndex l) (freeIndex k) (anchor_ne_free _ (by decide) _)
    (freeIndex_ne hqk') (anchor_ne_free _ (by decide) _)
  simp only [config_freeIndex] at hR hS
  change s ≤ |sarea (1, d) P Q| at hR
  change s ≤ |sarea (f, 1) Q L| at hS
  have eR : sarea (1, d) P Q =
      -((1 - P.1) * (Q.2 - d) + (d - P.2) * (1 - Q.1)) := by unfold sarea; ring
  have eS : sarea (f, 1) Q L =
      -((1 - L.2) * (Q.1 - f) + (f - L.1) * (1 - Q.2)) := by unfold sarea; ring
  rw [eR, abs_neg, abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hP.2.1) (sub_nonneg.mpr hqv.le))
    (mul_nonneg (sub_nonneg.mpr hdp.le) (sub_nonneg.mpr hQ.2.1)))] at hR
  rw [eS, abs_neg, abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hL.2.2.2) (sub_nonneg.mpr hqu.le))
    (mul_nonneg (sub_nonneg.mpr hLx.le) (sub_nonneg.mpr hQ.2.2.2)))] at hS
  have hSmall := top_in_small_rectangle hdlo.le (hdh.trans hhhi.le) hflo.le (hfc.trans hchi.le)
    hpx.le hpy.le hlx.le hly.le hqv.le hqu.le hQ.2.1 hQ.2.2.2 hR hS
  have ht := signed_clearance hm 3 2 (freeIndex l) (by decide) (anchor_ne_free _ (by decide) _)
    (anchor_ne_free _ (by decide) _) (by
      rw [config_freeIndex]
      change 0 < sarea (f, 1) (1, d) Q
      rw [sarea_swap₁₂]
      exact neg_pos.mpr hl)
  rw [config_freeIndex] at ht
  change s ≤ sarea (f, 1) (1, d) Q at ht
  unfold sarea at ht
  nlinarith only [ht, hSmall]

/-- The corresponding occupancy exclusion after transposition and for count rows. -/
theorem side_pair_opposite_top_excluded {h c d f : ℝ} {X : Fin 5 → Point}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (hside : (2 ≤ cellCount h c d f X .right ∧ 1 ≤ cellCount h c d f X .left) ∨
      (2 ≤ cellCount h c d f X .left ∧ 1 ≤ cellCount h c d f X .right))
    (htop : 1 ≤ cellCount h c d f X .top) : False := by
  rcases hside with ⟨hr, hl⟩ | ⟨hl, hr⟩
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hr
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hl
    obtain ⟨l, hl⟩ := Finset.card_pos.mp htop
    exact not_right_pair_left_top hA hX hm hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj)
      (mem_cellLabels.mp hk) (mem_cellLabels.mp hl)
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hl
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hr
    obtain ⟨l, hl⟩ := Finset.card_pos.mp htop
    exact not_right_pair_left_top (X := transpose ∘ X) (anchors_transpose hA)
      (fun i => unitSquare_transpose (hX i)) (by rwa [minTriangleArea_transpose]) hij (inCell_transpose (mem_cellLabels.mp hi))
      (inCell_transpose (mem_cellLabels.mp hj)) (inCell_transpose (mem_cellLabels.mp hk))
      (inCell_transpose (mem_cellLabels.mp hl))

end Heilbronn.Ten.OneCorner
