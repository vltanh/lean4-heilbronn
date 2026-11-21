module

public import Heilbronn.Ten.SixBoundary.SidePairCases.CapBounds

/-! The lower support area and the clearance sums above HC. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Normalization

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Mode}

theorem lower_ears_bound (hA : NAnchors a h b c e f) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hP : p ≤ a*(c-b)) (hQ : q ≤ b*(h-a)) :
    p+q+2*Real.sqrt (p*q) ≤ h*c := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := hA
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have hs := mul_pos hh hc
  have ha0 : 0 ≤ a/h := div_nonneg ha.le hh.le
  have ha1 : a/h ≤ 1 := (div_le_one hh).mpr hah.le
  have hb0 : 0 ≤ b/c := div_nonneg hb.le hc.le
  have hb1 : b/c ≤ 1 := (div_le_one hc).mpr hbc.le
  have hu : p/(h*c) ≤ (a/h)*(1-b/c) := by
    calc
      p/(h*c) ≤ (a*(c-b))/(h*c) := div_le_div_of_nonneg_right hP hs.le
      _ = _ := by field_simp
  have hv : q/(h*c) ≤ (1-a/h)*(1-(1-b/c)) := by
    calc
      q/(h*c) ≤ (b*(h-a))/(h*c) := div_le_div_of_nonneg_right hQ hs.le
      _ = _ := by field_simp; ring
  have hh := Nine.TypeII.hs_product_bound ha0 ha1 (sub_nonneg.mpr hb1) (sub_le_self 1 hb0)
    (div_nonneg hq hs.le) hu hv
  have he : Real.sqrt (p/(h*c)*(q/(h*c))) = Real.sqrt (p*q)/(h*c) := by
    rw [div_mul_div_comm,← pow_two,Real.sqrt_div (mul_nonneg hp hq),Real.sqrt_sq_eq_abs,abs_of_pos hs]
  rw [he,← add_div,← mul_div_assoc,← add_div,div_le_iff₀ hs,one_mul] at hh
  exact hh

theorem Setting.four_floor (p : Setting a h b c e f X m) : 4*(93/1000) ≤ h*c := by
  have ha := lower_ear_bounds p.anchors p.clearance
  have h := lower_ears_bound p.anchors (by norm_num) (by norm_num) ha.1 ha.2
  rw [← pow_two,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 93/1000)] at h
  linarith only [h]

private theorem ear_floor {p q : ℝ} (hA : NAnchors a h b c e f)
    (hP : p ≤ a*(c-b)) (hQ : q ≤ b*(h-a))
    (hpq : p = 93/1000 ∧ q = 3*(93/1000) ∨ p = 3*(93/1000) ∧ q = 93/1000) :
    (149/20)*(93/1000) ≤ h*c := by
  have hm : 0 ≤ p ∧ 0 ≤ q := by rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have h := lower_ears_bound hA hm.1 hm.2 hP hQ
  have hp : p+q = 4*(93/1000) := by rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have hq : p*q = 3*(93/1000)^2 := by rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  rw [hp,hq,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 93/1000)] at h
  have hroot : (69/40:ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [h,hroot]

theorem Setting.c_right_max (p : Setting a h b c e f X m) {M : ℝ} (he : e ≤ M) :
    3*(93/1000) ≤ M*(1-c) := by
  have hcost := (right_costs (by norm_num) p.anchors (p.square 1) p.side_area).2.2.1
  obtain ⟨ha,_,_,_,_,hc,hae,_,_,_⟩ := p.anchors
  exact (hcost.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (p.square 1).2.1 c)
    (ha.trans_le hae).le)).trans (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hc.le))

theorem Setting.e_support_floor (p : Setting a h b c e f X m) : 13857/17926 ≤ e := by
  have hb := (lower_contacts_gt p.anchors p.clearance).2
  obtain ⟨ha,_,_,_,_,_,hae,_,_,_⟩ := p.anchors
  nlinarith only [p.support,mul_le_mul_of_nonneg_left (sub_le_sub_left hb.le 1) (ha.trans_le hae).le]

theorem Setting.above_sum (p : Setting a h b c e f X m) {rho : ℝ} (hr : rho ≤ h*c)
    (i : Fin 4) (hi : 0 < sarea (0,h) (c,0) (X i)) :
    rho+93/1000 ≤ (X i).1+(X i).2 := by
  have hd := anchor_free_area_ge p.clearance 1 3 (by decide) (by decide) (by decide) i
  change 93/1000 ≤ |sarea (0,h) (c,0) (X i)| at hd
  rw [abs_of_pos hi] at hd
  unfold sarea at hd
  obtain ⟨_,_,hh,_,_,hc,_,_,_,_⟩ := p.anchors
  nlinarith only [hd,hr,mul_le_mul_of_nonneg_right hh.le (p.square i).1,
    mul_le_mul_of_nonneg_right hc.le (p.square i).2.2.1]

/-- A side-pair forces any lower point into the central support cell. -/
theorem Setting.central (p : Setting a h b c e f X .top) :
    InLowerSupportCell a h b c (X 0) .II := by
  let P := X 0
  have hL : InCell a h b c e f P .lower := p.lower rfl
  have hneAC := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le p.clearance)
    0 3 6 (by decide) (by decide) (by decide)
  have hneHB := sarea_ne_zero_of_min_pos ((by norm_num : (0:ℝ) < 93/2000).trans_le p.clearance)
    1 2 6 (by decide) (by decide) (by decide)
  change sarea (0,a) (c,0) P ≠ 0 at hneAC
  change sarea (0,h) (b,0) P ≠ 0 at hneHB
  have cmax := p.c_right_max (exterior_anchor_bounds p.anchors p.clearance).2.2.1
  norm_num at cmax
  have hc' : c ≤ 628/907 := by linarith only [cmax]
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  have hv : h*c ≤ c := by simpa using mul_le_mul_of_nonneg_right hh.le (hb.trans hbc).le
  have hABC := (lower_ear_bounds p.anchors p.clearance).1
  have hABH := (lower_ear_bounds p.anchors p.clearance).2
  have hac : 0 < sarea (0,a) (c,0) P := (lt_or_gt_of_ne hneAC).resolve_left (fun hn => by
    have hin : InTriangle P (0,a) (b,0) (c,0) := ⟨hL.2.1,hL.2.2.1,by
      rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
    have hz := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 0 2 3 6 (by decide) hin
    change 3*QuadrilateralThree.Threshold.affine.real ≤ sarea (0,a) (b,0) (c,0) at hz
    have hABC : 3*(93/1000) ≤ a*(c-b) := by
      unfold sarea at hz
      norm_num [QuadrilateralThree.Threshold.real] at hz
      nlinarith only [hz]
    have hm := ear_floor p.anchors hABC hABH (Or.inr ⟨rfl,rfl⟩)
    linarith only [hm,hv,hc'])
  have hhb : 0 < sarea (0,h) (b,0) P := (lt_or_gt_of_ne hneHB).resolve_left (fun hn => by
    have hin : InTriangle P (0,h) (0,a) (b,0) := ⟨hL.1,hL.2.1,by
      rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
    have hz := QuadrilateralThree.one_triangle_cost (t := .affine) p.clearance 1 0 2 6 (by decide) hin
    change 3*QuadrilateralThree.Threshold.affine.real ≤ sarea (0,h) (0,a) (b,0) at hz
    have hABH : 3*(93/1000) ≤ b*(h-a) := by
      unfold sarea at hz
      norm_num [QuadrilateralThree.Threshold.real] at hz
      nlinarith only [hz]
    have hm := ear_floor p.anchors hABC hABH (Or.inl ⟨rfl,rfl⟩)
    linarith only [hm,hv,hc'])
  exact ⟨⟨hhb,hL.2.2.1,hL.2.2.2⟩,⟨hL.1,hac,hL.2.2.2⟩⟩

theorem Setting.lower_floor (p : Setting a h b c e f X .top) : 135501/250000 ≤ h*c := by
  let P := X 0
  have hp : InCell a h b c e f P .lower := p.lower rfl
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := p.anchors
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have hs : 0 < sarea (c,0) (0,h) (0,0) := by
    unfold sarea
    nlinarith only [mul_pos hh hc]
  have hA : (0,a) ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea hs (by simp [sarea])
      (by simp [sarea]; positivity) (by unfold sarea; nlinarith only [mul_pos hc (sub_pos.mpr hah)])
  have hB : (b,0) ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea hs (by simp [sarea]; positivity)
      (by simp [sarea]) (by unfold sarea; nlinarith only [mul_pos hh (sub_pos.mpr hbc)])
  have hP : P ∈ convexHull ℝ ({(c,0),(0,h),(0,0)} : Set Point) :=
    mem_convexHull_of_sarea hs (by unfold sarea; nlinarith only [mul_nonneg hh.le (p.square 0).1])
      (by unfold sarea; nlinarith only [mul_nonneg hc.le (p.square 0).2.2.1]) hp.2.2.2.le
  have hm : 93/2000 ≤ minTriangleArea ![(c,0),(0,h),(0,a),(b,0),P] :=
    min_sub p.clearance _ ![3,1,0,2,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have he := Nine.TypeII.endpointTriangleTheorem _ _ _ _ _ _ hA hB hP
  rw [triangleArea_eq,abs_of_pos hs] at he
  unfold sarea at he
  have hhh : (93/1000 : ℝ) ≤ Nine.TypeII.kEnd*(h*c) := by nlinarith only [hm,he]
  have hsqr := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have ht : (3+2*Real.sqrt 2)*Nine.TypeII.kEnd = 1 := by
    unfold Nine.TypeII.kEnd
    nlinarith only [hsqr]
  have hpos : 0 ≤ 3+2*Real.sqrt 2 := by positivity
  have hp := mul_le_mul_of_nonneg_left hhh hpos
  rw [← mul_assoc,ht,one_mul] at hp
  have hr : (707/500:ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [hp,hr]

/-- The central lower point sharpens the contact cost when `a c ≤ b h`. -/
theorem Setting.central_bh (p : Setting a h b c e f X .top) (ho : a*c ≤ b*h) :
    (93/1000)*(c+b) ≤ h*b*(c-b) := by
  obtain ⟨ha,hah,_,hb,hbc,_,_,_,_,_⟩ := p.anchors
  have hAB := p.area_ge 0 2 6 (by decide) (by decide) (by decide) (p.lower rfl).2.1
  have hHC := p.area_ge 3 1 6 (by decide) (by decide) (by decide) (p.lower rfl).2.2.2
  change (93/1000 : ℝ) ≤ sarea (0,a) (b,0) (X 0) at hAB
  change (93/1000 : ℝ) ≤ sarea (c,0) (0,h) (X 0) at hHC
  have hg := (central_coordinate_constraints p.anchors p.clearance 0 p.central).2.2.1
  have hh := ha.trans hah
  have hc := hb.trans hbc
  have hp : (93/1000)*(c+b) ≤ c*b*(h-a) - (b*h-a*c)*(X 0).1 := by
    unfold sarea at hAB hHC
    nlinarith only [mul_le_mul_of_nonneg_left hAB hc.le,mul_le_mul_of_nonneg_left hHC hb.le]
  have hr : (c*(h-a))*((93/1000)*(c+b)) ≤ (c*(h-a))*(h*b*(c-b)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg hh.le (sub_nonneg.mpr hbc.le)),
      mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ho)]
  exact le_of_mul_le_mul_left hr (mul_pos hc (sub_pos.mpr hah))


end

end Heilbronn.Ten.SixBoundary.SidePairCases
