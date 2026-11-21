module

public import Heilbronn.Ten.SevenBoundary.Setting
public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle

/-!
# Exterior placements at seven contacts

The two lower corner caps are empty at doubled clearance `93/1000`.
Each upper cap holds at most two free points, using the same five-point
endpoint theorem as the nine-point development.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary

open Nine.TypeII (inCellV_bound_scalar kEnd kEnd_pos endpointTriangleTheorem)

/-- The corner between two double-contact sides contains no further point at
doubled clearance `93/1000`. -/
theorem lowerCorner_pos {a b L J x y : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hL : L ≤ 1 - a) (hJ : J ≤ 1 - b)
    (hx' : 93 / 1000 ≤ L * x) (hy' : 93 / 1000 ≤ J * y)
    (habs : 93 / 1000 ≤ |sarea (0, a) (b, 0) (x, y)|) :
    0 < sarea (0, a) (b, 0) (x, y) := by
  have hAD : (0 : ℝ) < 1 - a := by linarith
  have hBD : (0 : ℝ) < 1 - b := by linarith
  have hx := hx'.trans (mul_le_mul_of_nonneg_right hL hx)
  have hy := hy'.trans (mul_le_mul_of_nonneg_right hJ hy)
  by_contra! hbad
  rw [abs_of_nonpos hbad] at habs
  have hs : 93 / 1000 ≤ a * b - a * x - b * y := by unfold sarea at habs; nlinarith only [habs]
  have hkey : (93 / 1000) * ((1 - a) + (1 - b) - (1 - a) * (1 - b)) ≤
      (1 - a) * (1 - b) * (a * b) := by
    nlinarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le hBD.le),
      mul_le_mul_of_nonneg_left hy (mul_nonneg hb.le hAD.le),
      mul_le_mul_of_nonneg_left hs (mul_nonneg hAD.le hBD.le)]
  have hu : (93 / 1000 : ℝ) ≤ (5 * Real.sqrt 5 - 11) / 2 :=
    inCellV_bound_scalar hAD (by linarith) hBD (by linarith) (by simpa only [sub_sub_cancel] using hkey)
  have h5 : Real.sqrt 5 < 123 / 55 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith only [hu, h5]

private theorem area_ge {P : Fin 10 → Point} (hmin : 93 / 2000 ≤ minTriangleArea P)
    (i j k : Fin 10) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    93 / 1000 ≤ |sarea (P i) (P j) (P k)| := by
  have h := two_le_abs (area_of_le_min hmin i j k hij hjk hik)
  linarith only [h]

/-- The left and right lower edges of the heptagon have positive area
with every free point. -/
theorem lower_edges_pos {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    (i : Fin 10) (hi : 7 ≤ i.val) (hiSq : InOpenSquare (sevenConfig a h b c d e f X Y Z i)) :
    let P := sevenConfig a h b c d e f X Y Z
    0 < sarea (0, a) (b, 0) (P i) ∧ 0 < sarea (c, 0) (1, d) (P i) := by
  dsimp only
  let P := sevenConfig a h b c d e f X Y Z
  let p := P i
  obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, _, _⟩, _, _⟩ := hA
  have hn (j : Fin 10) (hj : j.val < 7) : j ≠ i := fun he => by rw [he] at hj; omega
  have hL := area_ge hmin 1 0 i (by decide) (hn _ (by decide)) (hn _ (by decide))
  have hJ := area_ge hmin 2 3 i (by decide) (hn _ (by decide)) (hn _ (by decide))
  have hR := area_ge hmin 4 5 i (by decide) (hn _ (by decide)) (hn _ (by decide))
  change 93 / 1000 ≤ |sarea (0, h) (0, a) p| at hL
  change 93 / 1000 ≤ |sarea (b, 0) (c, 0) p| at hJ
  change 93 / 1000 ≤ |sarea (1, d) (1, e) p| at hR
  rw [show sarea (0, h) (0, a) p = (h - a) * p.1 by unfold sarea; ring,
    abs_of_pos (mul_pos (sub_pos.mpr hah) hiSq.1)] at hL
  rw [show sarea (b, 0) (c, 0) p = (c - b) * p.2 by unfold sarea; ring,
    abs_of_pos (mul_pos (sub_pos.mpr hbc) hiSq.2.2.1)] at hJ
  rw [show sarea (1, d) (1, e) p = (e - d) * (1 - p.1) by unfold sarea; ring,
    abs_of_pos (mul_pos (sub_pos.mpr hde) (sub_pos.mpr hiSq.2.1))] at hR
  have hab := area_ge hmin 0 2 i (by decide) (hn _ (by decide)) (hn _ (by decide))
  have hcd := area_ge hmin 3 4 i (by decide) (hn _ (by decide)) (hn _ (by decide))
  change 93 / 1000 ≤ |sarea (0, a) (b, 0) p| at hab
  change 93 / 1000 ≤ |sarea (c, 0) (1, d) p| at hcd
  have e : sarea (0, d) (1 - c, 0) (1 - p.1, p.2) = sarea (c, 0) (1, d) p := by
    unfold sarea
    ring
  refine ⟨lowerCorner_pos ha (hah.trans hh) hb (hbc.trans hc) hiSq.1.le hiSq.2.2.1.le
    (by linarith) (by linarith) hL hJ hab, ?_⟩
  rw [← e]
  exact lowerCorner_pos hd (hde.trans he) (sub_pos.mpr hc)
    (by linarith [hb.trans hbc]) (sub_nonneg.mpr hiSq.2.1.le) hiSq.2.2.1.le
    (by linarith) (by linarith) hR hJ (by rwa [e])

private theorem upper_cap_bound {a h b c f e d : ℝ} (hA : SevenAnchors a h b c d e f)
    (ear₁ : 93 / 1000 ≤ a * (c - b)) (ear₂ : 93 / 1000 ≤ b * (h - a))
    (ear₃ : 93 / 1000 ≤ (1 - c) * (e - d)) : f * (1 - h) ≤ 1 - 5 * (93 / 1000) := by
  obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, _, hfc⟩, _, _⟩ := hA
  have hm : 0 < c - b := sub_pos.mpr hbc
  have hc₀ := hb.trans hbc
  have hprod : (93 / 1000) * c ≤ h * b * (c - b) := by
    nlinarith only [mul_le_mul_of_nonneg_right ear₁ hb.le, mul_le_mul_of_nonneg_right ear₂ hm.le]
  have hsq := mul_nonneg (show 0 ≤ h by linarith only [hah, ha]) (sq_nonneg (2*b-c))
  have hc₁ : 4 * (93 / 1000) ≤ h * c := by
    apply le_of_mul_le_mul_right _ hc₀
    linarith only [hprod, hsq]
  have hcost : 93 / 1000 ≤ 1 - c :=
    ear₃.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show e - d ≤ 1 by linarith) (sub_nonneg.mpr hc.le))
  have harea := mul_le_mul_of_nonneg_right hfc (sub_nonneg.mpr hh.le)
  linarith only [hc₁, hcost, harea]

private theorem left_upper_bound {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z)) :
    f * (1 - h) ≤ 1 - 5 * (93 / 1000) := by
  have ea := area_ge hmin 0 2 3 (by decide) (by decide) (by decide)
  have eb := area_ge hmin 0 2 1 (by decide) (by decide) (by decide)
  have ec := area_ge hmin 3 4 5 (by decide) (by decide) (by decide)
  have hA' := hA
  obtain ⟨⟨ha, hah, _, hb, hbc, hc, _, hde, _, _, _⟩, _, _⟩ := hA'
  change 93 / 1000 ≤ |sarea (0, a) (b, 0) (c, 0)| at ea
  change 93 / 1000 ≤ |sarea (0, a) (b, 0) (0, h)| at eb
  change 93 / 1000 ≤ |sarea (c, 0) (1, d) (1, e)| at ec
  rw [show sarea (0, a) (b, 0) (c, 0) = a * (c - b) by unfold sarea; ring,
    abs_of_pos (mul_pos ha (sub_pos.mpr hbc))] at ea
  rw [show sarea (0, a) (b, 0) (0, h) = b * (h - a) by unfold sarea; ring,
    abs_of_pos (mul_pos hb (sub_pos.mpr hah))] at eb
  rw [show sarea (c, 0) (1, d) (1, e) = (1 - c) * (e - d) by unfold sarea; ring,
    abs_of_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hde))] at ec
  exact upper_cap_bound hA ea eb ec

/-- The three free points cannot all lie in the left upper cap. -/
theorem not_all_in_left_upper_cap {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    (hX : InTriangle X (0, h) (f, 1) (0, 1)) (hY : InTriangle Y (0, h) (f, 1) (0, 1))
    (hZ : InTriangle Z (0, h) (f, 1) (0, 1)) : False := by
  have hsub : 93 / 2000 ≤ minTriangleArea ![(0, h), (f, 1), X, Y, Z] :=
    min_sub hmin _ ![1, 6, 7, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hbound := endpointTriangleTheorem _ _ _
    X Y Z (mem_convexHull_of_inTriangle hX) (mem_convexHull_of_inTriangle hY)
      (mem_convexHull_of_inTriangle hZ)
  rw [triangleArea_eq, abs_of_pos (inTri_pos hX),
    show sarea (0, h) (f, 1) (0, 1) = f * (1 - h) by unfold sarea; ring] at hbound
  have hupper := mul_le_mul_of_nonneg_left (left_upper_bound hA hmin) kEnd_pos.le
  have hrad : (41 / 29 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold kEnd at hbound hupper
  linarith only [hsub.trans hbound, hupper, hrad]

/-- The three free points cannot all lie in the right upper cap. -/
theorem not_all_in_right_upper_cap {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    (hX : InTriangle X (f, 1) (1, e) (1, 1)) (hY : InTriangle Y (f, 1) (1, e) (1, 1))
    (hZ : InTriangle Z (f, 1) (1, e) (1, 1)) : False := by
  let g : SquareSymmetry := ⟨false, true, false⟩
  let σ : Fin 10 → Fin 10 := ![4, 5, 3, 2, 0, 1, 6, 7, 8, 9]
  have hinj : Function.Injective σ := by decide
  let τ : Equiv.Perm (Fin 10) := Equiv.ofBijective σ hinj.bijective_of_finite
  have heq : sevenConfig d e (1-c) (1-b) a h (1-f) (g.apply X) (g.apply Y) (g.apply Z) =
      g.apply ∘ (sevenConfig a h b c d e f X Y Z ∘ τ) := by
    funext i
    fin_cases i <;> simp [sevenConfig, g, τ, σ, SquareSymmetry.apply]
  have hA' : SevenAnchors d e (1-c) (1-b) a h (1-f) := by
    obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hbf, hfc⟩, hae, hdh⟩ := hA
    unfold SevenAnchors Nine.SevenBoundary.SevenAnchors
    refine ⟨⟨hd, hde, he, ?_, ?_, ?_, ha, hah, hh, ?_, ?_⟩, hdh, hae⟩ <;> linarith
  have hmin' : 93 / 2000 ≤
      minTriangleArea (sevenConfig d e (1-c) (1-b) a h (1-f) (g.apply X) (g.apply Y) (g.apply Z)) := by
    rwa [heq, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
  have hin {P : Point} (hP : InTriangle P (f, 1) (1, e) (1, 1)) :
      InTriangle (g.apply P) (0, e) (1-f, 1) (0, 1) := by
    obtain ⟨h₁, h₂, h₃⟩ := hP
    change InTriangle (1 - P.1, P.2) (0, e) (1 - f, 1) (0, 1)
    unfold InTriangle sarea at *
    exact ⟨by linarith only [h₁], by linarith only [h₃], by linarith only [h₂]⟩
  exact not_all_in_left_upper_cap hA' hmin' (hin hX) (hin hY) (hin hZ)

/-- Each free point is strictly inside the anchor heptagon or one of the two
upper corner triangles. The excluded boundary faces are actual collinear
triples. -/
theorem free_placement {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    (i : Fin 10) (hi : 7 ≤ i.val) (hiSq : InOpenSquare (sevenConfig a h b c d e f X Y Z i)) :
    let p := sevenConfig a h b c d e f X Y Z i
    Nine.SevenBoundary.InHeptagon a h b c d e f p ∨
      InTriangle p (0,h) (f,1) (0,1) ∨ InTriangle p (f,1) (1,e) (1,1) := by
  dsimp only
  let Q := sevenConfig a h b c d e f X Y Z
  let p := Q i
  obtain ⟨hAB, hCD⟩ := lower_edges_pos hA hmin i hi hiSq
  obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hbf, hfc⟩, _, _⟩ := hA
  have hf : 0 < f := hb.trans_le hbf
  have hf₁ : f < 1 := hfc.trans_lt hc
  have hn (j : Fin 10) (hj : j.val < 7) : j ≠ i := fun he => by rw [he] at hj; omega
  have hpos : 0 < minTriangleArea Q := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hmin
  have hLH : sarea (f, 1) (0, h) p ≠ 0 :=
    sarea_ne_zero_of_min_pos hpos 6 1 i (by decide) (hn 1 (by decide)) (hn 6 (by decide))
  have hRF : sarea (1, e) (f, 1) p ≠ 0 :=
    sarea_ne_zero_of_min_pos hpos 5 6 i (by decide) (hn 6 (by decide)) (hn 5 (by decide))
  rcases lt_or_gt_of_ne hLH with hL | hL
  · right
    left
    refine ⟨?_, ?_, ?_⟩
    · rw [sarea_swap₁₂ (f, 1) (0, h) p]
      exact neg_pos.mpr hL
    · have hs : sarea (f, 1) (0, 1) p = f * (1 - p.2) := by unfold sarea; ring
      rw [hs]
      exact mul_pos hf (sub_pos.mpr hiSq.2.2.2)
    · have hs : sarea (0, 1) (0, h) p = (1 - h) * p.1 := by unfold sarea; ring
      rw [hs]
      exact mul_pos (sub_pos.mpr hh) hiSq.1
  · rcases lt_or_gt_of_ne hRF with hR | hR
    · right
      right
      refine ⟨?_, ?_, ?_⟩
      · rw [sarea_swap₁₂ (1, e) (f, 1) p]
        exact neg_pos.mpr hR
      · have hs : sarea (1, e) (1, 1) p = (1 - e) * (1 - p.1) := by unfold sarea; ring
        rw [hs]
        exact mul_pos (sub_pos.mpr he) (sub_pos.mpr hiSq.2.1)
      · have hs : sarea (1, 1) (f, 1) p = (1 - f) * (1 - p.2) := by unfold sarea; ring
        rw [hs]
        exact mul_pos (sub_pos.mpr hf₁) (sub_pos.mpr hiSq.2.2.2)
    · left
      refine ⟨hAB, ?_, hCD, ?_, hR, hL, ?_⟩
      · have hs : sarea (b, 0) (c, 0) p = (c - b) * p.2 := by unfold sarea; ring
        rw [hs]
        exact mul_pos (sub_pos.mpr hbc) hiSq.2.2.1
      · have hs : sarea (1, d) (1, e) p = (e - d) * (1 - p.1) := by unfold sarea; ring
        rw [hs]
        exact mul_pos (sub_pos.mpr hde) (sub_pos.mpr hiSq.2.1)
      · have hs : sarea (0, h) (0, a) p = (h - a) * p.1 := by unfold sarea; ring
        rw [hs]
        exact mul_pos (sub_pos.mpr hah) hiSq.1

end Heilbronn.Ten.SevenBoundary
