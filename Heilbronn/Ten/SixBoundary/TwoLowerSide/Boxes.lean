module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Geometry
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors

/-! The rational boxes for the central, mixed, and narrow lower placements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Normalization
open Cert.Expr

/-- The fourteen physical coordinates in the order of the manuscript. -/
def physical (a h b c e f : ℝ) (X : Fin 4 → Point) : Fin 14 → ℝ :=
  ![a, b, c, e, f, h, (X 0).1, (X 0).2, (X 1).1, (X 1).2,
    (X 2).1, (X 2).2, (X 3).1, (X 3).2]

def WithinBox (B : Box) (z : Fin 14 → ℝ) : Prop :=
  ∀ i : Fin 14, (B.lo i : ℝ) ≤ z i ∧ z i ≤ (B.hi i : ℝ)

private theorem box_width (B : Box) (i : Fin 14) : B.lo i < B.hi i := by
  cases B <;> fin_cases i <;> decide +kernel

def unitCoordinates (B : Box) (z : Fin 14 → ℝ) (i : ℕ) : ℝ :=
  if hi : i < 14 then (z ⟨i, hi⟩ - (B.lo i : ℝ)) / ((B.hi i : ℝ) - (B.lo i : ℝ)) else 0

theorem unitCoordinates_mem {B : Box} {z : Fin 14 → ℝ} (h : WithinBox B z) (i : ℕ) :
    0 ≤ unitCoordinates B z i ∧ unitCoordinates B z i ≤ 1 := by
  unfold unitCoordinates
  split
  · rename_i hi
    have hd : (B.lo i : ℝ) < (B.hi i : ℝ) := by exact_mod_cast box_width B ⟨i, hi⟩
    exact ⟨div_nonneg (sub_nonneg.mpr (h ⟨i, hi⟩).1) (sub_nonneg.mpr hd.le),
      (div_le_iff₀ (sub_pos.mpr hd)).mpr (by linarith only [(h ⟨i, hi⟩).2])⟩
  · norm_num

@[simp] theorem eval_coordinate {B : Box} {z : Fin 14 → ℝ} {i : ℕ} (hi : i < 14) :
    (coordinate B i).eval (unitCoordinates B z) = z ⟨i, hi⟩ := by
  have hd : (B.lo i : ℝ) < (B.hi i : ℝ) := by exact_mod_cast box_width B ⟨i, hi⟩
  simp only [coordinate, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub,
    unitCoordinates, dite_eq_left hi]
  field_simp [ne_of_gt (sub_pos.mpr hd)]
  ring

theorem boxFactor_nonneg {B : Box} {z : Fin 14 → ℝ}
    (h : WithinBox B z) (i : ℕ) (hi : i < 28) :
    0 ≤ (boxFactor B i).eval (unitCoordinates B z) := by
  have h14 : i/2 < 14 := by omega
  unfold boxFactor
  split
  · simpa only [eval_minus, eval_coordinate h14, eval_k] using sub_nonneg.mpr (h ⟨i/2, h14⟩).1
  · simpa only [eval_minus, eval_coordinate h14, eval_k] using sub_nonneg.mpr (h ⟨i/2, h14⟩).2

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}
local notation "V" => sixConfig a h b c e f X

private theorem floor_parts (hA : NAnchors a h b c e f) {rho : ℝ} (hr : rho ≤ h*c) :
    rho ≤ c ∧ rho ≤ h := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := hA
  exact ⟨by simpa using hr.trans (mul_le_mul_of_nonneg_right hh.le (hb.trans hbc).le),
    by simpa using hr.trans (mul_le_mul_of_nonneg_left hc.le (ha.trans hah).le)⟩

/-- The two sides of the diagonal give the sum bounds used in every box. -/
theorem LowerData.diagonal_sums (p : LowerData a h b c e f X) (B : Box)
    (hr : (B.rho : ℝ) ≤ h*c) :
    (B.rho : ℝ) + 93/1000 ≤ (X 2).1 + (X 2).2 ∧
    (B.rho : ℝ) + 93/1000 ≤ (X 3).1 + (X 3).2 ∧
    (X 0).1 + (X 0).2 ≤ (1 - 93/1000)/(B.rho : ℝ) ∧
    (X 1).1 + (X 1).2 ≤ (1 - 93/1000)/(B.rho : ℝ) := by
  obtain ⟨hc', hh'⟩ := floor_parts p.anchors hr
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := p.anchors
  have hprod : h*c ≤ 1 := by
    simpa using mul_le_mul hh.le hc.le (hb.trans hbc).le zero_le_one
  have upper (i : Fin 4) (hi : 0 < sarea (0, h) (c, 0) (X i)) :
      (B.rho : ℝ) + 93/1000 ≤ (X i).1 + (X i).2 := by
    have hs := anchor_free_area_ge p.clearance 1 3 (by decide) (by decide) (by decide) i
    change 93/1000 ≤ |sarea (0,h) (c,0) (X i)| at hs
    rw [abs_of_pos hi] at hs
    unfold sarea at hs
    nlinarith only [hs, hr, mul_le_mul_of_nonneg_right hh.le (p.square i).1,
      mul_le_mul_of_nonneg_right hc.le (p.square i).2.2.1]
  have lower (i : Fin 4) (hi : InCell a h b c e f (X i) .lower) :
      (X i).1 + (X i).2 ≤ (1 - 93/1000)/(B.rho : ℝ) := by
    have ht : (0 : ℝ) < (B.rho : ℝ) := by cases B <;> norm_num [Box.rho]
    apply (le_div_iff₀ ht).mpr
    have hs := anchor_free_area_ge p.clearance 3 1 (by decide) (by decide) (by decide) i
    change 93/1000 ≤ |sarea (c,0) (0,h) (X i)| at hs
    rw [abs_of_pos (show 0 < sarea (c,0) (0,h) (X i) from hi.2.2.2)] at hs
    unfold sarea at hs
    nlinarith only [hs, hprod, mul_le_mul_of_nonneg_right hh' (p.square i).1,
      mul_le_mul_of_nonneg_right hc' (p.square i).2.2.1]
  exact ⟨upper 2 p.aboveR, upper 3 p.aboveS, lower 0 p.lowerP, lower 1 p.lowerQ⟩

theorem LowerData.central_box (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    WithinBox .central (physical a h b c e f X) := by
  obtain ⟨harea, _⟩ := central_support_area_closed p.anchors p.square p.clearance
    (by decide) p.lowerP p.lowerQ hP hQ
  obtain ⟨hc', hh'⟩ := floor_parts p.anchors harea.le
  obtain ⟨ha', hb'⟩ := lower_contacts_gt p.anchors p.clearance
  obtain ⟨hcostA, hcostB⟩ := central_support_costs p.clearance (by decide) hP hQ
  obtain ⟨_, _, hemax, hfmax⟩ := exterior_anchor_bounds p.anchors p.clearance
  obtain ⟨ha, hah, hh, hb, hbc, hc, hae, heh, hbf, hfc⟩ := p.anchors
  have hamax : a ≤ 6143/20000 := by
    linarith only [hcostA.trans (mul_le_mul_of_nonneg_right hc.le (sub_nonneg.mpr hah.le)), hh]
  have hbmax : b ≤ 6143/20000 := by
    linarith only [hcostB.trans (mul_le_mul_of_nonneg_right hh.le (sub_nonneg.mpr hbc.le)), hc]
  obtain ⟨hp, hq⟩ := central_coordinates_ge p.anchors p.clearance (by norm_num) ha'.le
    (by norm_num) hb'.le 0 (p.lower_open 0 p.lowerP) hP
  obtain ⟨hu, hv⟩ := central_coordinates_ge p.anchors p.clearance (by norm_num) ha'.le
    (by norm_num) hb'.le 1 (p.lower_open 1 p.lowerQ) hQ
  obtain ⟨hpmax, hqmax, _, _⟩ := central_coordinate_constraints p.anchors p.clearance 0 hP
  obtain ⟨humax, hvmax, _, _⟩ := central_coordinate_constraints p.anchors p.clearance 1 hQ
  obtain ⟨hr, hw⟩ := free_coordinates_ge_closed p.anchors p.clearance 2 (p.square 2)
  obtain ⟨hj, hk⟩ := free_coordinates_ge_closed p.anchors p.clearance 3 (p.square 3)
  norm_num at hp hq hu hv hpmax hqmax humax hvmax hemax hfmax
  intro i
  fin_cases i <;> norm_num [physical, Box.lo, Box.hi, Box.lower, Box.upper]
  exacts [⟨ha'.le, hamax⟩, ⟨hb'.le, hbmax⟩, ⟨hc', hc.le⟩, ⟨ha'.le.trans hae, hemax⟩,
    ⟨hb'.le.trans hbf, hfmax⟩, ⟨hh', hh.le⟩, ⟨hp, hpmax⟩, ⟨hq, hqmax⟩, ⟨hu, humax⟩,
    ⟨hv, hvmax⟩, ⟨hr, (p.square 2).2.1⟩, ⟨hw, (p.square 2).2.2.2⟩,
    ⟨hj, (p.square 3).2.1⟩, ⟨hk, (p.square 3).2.2.2⟩]

private theorem mixed_common (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II)
    {bmin bmax : ℝ} (hb0 : 0 ≤ bmin) (hbmin : bmin ≤ b) (hbmax : b ≤ bmax)
    (hbmax_pos : 0 < bmax) :
    let amin := (93 / 1000 : ℝ)/(1-bmin)
    let L := (93 / 1000 : ℝ)/(1-amin)
    amin ≤ a ∧ a ≤ 6143/20000 ∧
    (∀ i, L ≤ (X i).1 ∧ amin ≤ (X i).2) ∧
    (X 0).1 ≤ bmax - 2*(93/1000) ∧ (X 0).2 ≤ 1 - 2*(93/1000)/bmax ∧
    (93/1000)*(1+bmin)/(1-bmin) ≤ (X 1).1 ∧ (93/1000)*(1+amin)/(1-amin) ≤ (X 1).2 := by
  dsimp only
  let amin := (93 / 1000 : ℝ)/(1-bmin)
  obtain ⟨hcost, _⟩ := mixed_support_costs p.clearance (by decide) hP hQ
  obtain ⟨hABC, _⟩ := lower_ear_bounds p.anchors p.clearance
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := p.anchors
  have hf : bmin < 1 := hbmin.trans_lt (hbc.trans hc)
  have hamin : amin ≤ a := by
    apply (div_le_iff₀ (sub_pos.mpr hf)).mpr
    nlinarith only [hABC, mul_le_mul_of_nonneg_right (show c-b ≤ 1-bmin by linarith only [hbmin,hc]) ha.le]
  have hamin0 : 0 ≤ amin := div_nonneg (by norm_num) (sub_nonneg.mpr hf.le)
  have hamin1 : amin < 1 := hamin.trans_lt (hah.trans hh)
  have hamax : a ≤ 6143/20000 := by
    linarith only [hcost.trans (mul_le_mul_of_nonneg_right hc.le (sub_nonneg.mpr hah.le)), hh]
  have hcoord (i : Fin 4) : (93 / 1000 : ℝ)/(1-amin) ≤ (X i).1 ∧ amin ≤ (X i).2 := by
    obtain ⟨hx, hy⟩ := free_span_clearance_closed p.anchors p.clearance i (p.square i)
    constructor
    · apply (div_le_iff₀ (sub_pos.mpr hamin1)).mpr
      nlinarith only [hx, mul_le_mul_of_nonneg_right (show h-a ≤ 1-amin by linarith only [hh,hamin])
        (p.square i).1]
    · apply (div_le_iff₀ (sub_pos.mpr hf)).mpr
      nlinarith only [hy, mul_le_mul_of_nonneg_right (show c-b ≤ 1-bmin by linarith only [hc,hbmin])
        (p.square i).2.2.1]
  obtain ⟨hpx, _, hqy⟩ := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  have hQup : (X 0).2 ≤ 1 - 2*(93/1000)/bmax := by
    have hy' : 0 ≤ h-(X 0).2 := (pos_of_mul_pos_right
      ((by norm_num : (0:ℝ) < 2*(93/1000)).trans_le hqy) hb.le).le
    have hnew : 2*(93/1000) ≤ bmax * (1-(X 0).2) := by
      exact hqy.trans ((mul_le_mul_of_nonneg_right hbmax hy').trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hh.le _) hbmax_pos.le))
    have hg := (div_le_iff₀ hbmax_pos).mpr (by simpa [mul_comm] using hnew)
    linarith only [hg]
  obtain ⟨hu,hv⟩ := central_coordinates_ge p.anchors p.clearance hamin0 hamin hb0 hbmin
    1 (p.lower_open 1 p.lowerQ) hQ
  exact ⟨hamin, hamax, hcoord, by linarith only [hpx,hbmax], hQup, hu, hv⟩

/-- The mixed placement gives the rational lower and upper bounds on the bottom contact. -/
theorem LowerData.mixed_contact (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    (279/1000 : ℝ) ≤ b ∧ b ≤ 4283/6143 := by
  obtain ⟨hcost, hear⟩ := mixed_support_costs p.clearance (by decide) hP hQ
  obtain ⟨hABC, _⟩ := lower_ear_bounds p.anchors p.clearance
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  have hamax : a ≤ 6143/20000 := by
    linarith only [hcost.trans (mul_le_mul_of_nonneg_right hc.le (sub_nonneg.mpr hah.le)), hh]
  refine ⟨?_, ?_⟩
  · linarith only [hear.trans (mul_le_mul_of_nonneg_left (show h-a ≤ 1 by linarith only [ha,hh]) hb.le)]
  · nlinarith only [hABC, mul_le_mul_of_nonneg_right hamax (sub_nonneg.mpr hbc.le),
      mul_le_mul_of_nonneg_left (sub_le_sub_right hc.le b) (by norm_num : (0:ℝ) ≤ 6143/20000)]

theorem LowerData.mixed_box (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    WithinBox .mixed (physical a h b c e f X) := by
  have harea := mixed_support_area p.anchors p.clearance (by decide) p.lowerP p.lowerQ hP hQ
  obtain ⟨hc', hh'⟩ := floor_parts p.anchors harea
  obtain ⟨hb', hbmax⟩ := p.mixed_contact hP hQ
  obtain ⟨ha', hamax, hcoord, hpx, hqy, hu, hv⟩ :=
    mixed_common p hP hQ (by norm_num) hb' hbmax (by norm_num)
  obtain ⟨_, hq, _⟩ := mixed_coordinate_constraints p.anchors p.clearance
    0 (p.lower_open 0 p.lowerP) hP
  obtain ⟨humax, hvmax, _, _⟩ := central_coordinate_constraints p.anchors p.clearance 1 hQ
  obtain ⟨_, _, hemax, hfmax⟩ := exterior_anchor_bounds p.anchors p.clearance
  obtain ⟨_, _, hh, _, _, hc, hae, _, hbf, _⟩ := p.anchors
  norm_num at ha' hcoord hpx hqy hu hv hq humax hvmax hemax hfmax
  intro i
  fin_cases i <;> norm_num [physical, Box.lo, Box.hi, Box.lower, Box.upper]
  exacts [⟨ha', hamax⟩, ⟨hb', hbmax⟩, ⟨hc', hc.le⟩, ⟨ha'.trans hae, hemax⟩,
    ⟨hb'.trans hbf, hfmax⟩, ⟨hh', hh.le⟩, ⟨(hcoord 0).1, hpx⟩, ⟨hq, hqy⟩, ⟨hu, humax⟩,
    ⟨hv, hvmax⟩, ⟨(hcoord 2).1, (p.square 2).2.1⟩, ⟨(hcoord 2).2, (p.square 2).2.2.2⟩,
    ⟨(hcoord 3).1, (p.square 3).2.1⟩, ⟨(hcoord 3).2, (p.square 3).2.2.2⟩]

/-- With (Q) inside BCP, the two weighted ordinate clearances force a larger
diagonal area and bound the bottom contact ratio. -/
theorem LowerData.narrow_constraints (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InTriangle (X 1) (b, 0) (c, 0) (X 0)) :
    (91977/100000 : ℝ) ≤ h*c ∧ (313/1000)*c ≤ b ∧
      b ≤ (297/500)*c ∧ 3*(93/1000) ≤ (c-b)*(X 0).2 := by
  have hbcp : 3*(93/1000) ≤ sarea (b, 0) (c, 0) (X 0) := by
    have h₁ := p.area_ge 2 3 7 (by decide) (by decide) (by decide) hQ.1
    have h₂ := p.area_ge 3 6 7 (by decide) (by decide) (by decide) hQ.2.1
    have h₃ := p.area_ge 6 2 7 (by decide) (by decide) (by decide) hQ.2.2
    change 93/1000 ≤ sarea (b,0) (c,0) (X 1) at h₁
    change 93/1000 ≤ sarea (c,0) (X 0) (X 1) at h₂
    change 93/1000 ≤ sarea (X 0) (b,0) (X 1) at h₃
    linarith only [h₁,h₂,h₃,sarea_add_sarea_add_sarea (b,0) (c,0) (X 0) (X 1)]
  have hqy : 3*(93/1000) ≤ (c-b)*(X 0).2 := by simpa only [sarea, sub_zero, zero_sub, mul_zero,
    zero_mul, sub_zero] using hbcp
  obtain ⟨_,_,hpy⟩ := mixed_coordinate_constraints p.anchors p.clearance 0 (p.lower_open 0 p.lowerP) hP
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  let x := b/c
  have hc0 := hb.trans hbc
  have hx : 0 < x := div_pos hb hc0
  have hx1 : x < 1 := (div_lt_one hc0).mpr hbc
  have hS : (93/1000 : ℝ)*(2+x) ≤ (h*c)*x*(1-x) := by
    have e₁ : c*x = b := by dsimp [x]; field_simp
    have e₂ : c*(1-x) = c-b := by linarith only [e₁]
    have hu := mul_le_mul_of_nonneg_right hpy (sub_nonneg.mpr hx1.le)
    rw [show b*(h-(X 0).2)*(1-x) = c*(h-(X 0).2)*x*(1-x) by rw [←e₁]; ring] at hu
    have hv := mul_le_mul_of_nonneg_right hqy hx.le
    rw [←e₂] at hv
    nlinarith only [hu,hv]
  have hf : 0 < x*(1-x) := mul_pos hx (sub_pos.mpr hx1)
  have hob : (989/100 : ℝ)* (x*(1-x)) ≤ 2+x := by
    nlinarith only [sq_nonneg (1978*x-889)]
  have hfloor : (91977/100000 : ℝ) ≤ h*c := by
    have he := mul_le_mul_of_nonneg_left hob (by norm_num : (0:ℝ) ≤ 93/1000)
    apply le_of_mul_le_mul_right _ hf
    nlinarith only [he,hS]
  have hprod : h*c ≤ 1 := by
    simpa using mul_le_mul hh.le hc.le hc0.le zero_le_one
  have hpoly : x^2 - (907/1000)*x + 186/1000 ≤ 0 := by
    nlinarith only [hS,mul_le_mul_of_nonneg_right hprod hf.le]
  have hmin : (313/1000 : ℝ) ≤ x := by
    by_contra! hn
    nlinarith only [hpoly, mul_nonneg (sub_nonneg.mpr hn.le)
      (show 0 ≤ 297/500-x by linarith only [hn])]
  have hmax : x ≤ 297/500 := by
    by_contra! hn
    nlinarith only [hpoly, mul_nonneg (sub_nonneg.mpr hn.le)
      (show 0 ≤ x-313/1000 by linarith only [hn])]
  exact ⟨hfloor, (le_div_iff₀ hc0).mp hmin, (div_le_iff₀ hc0).mp hmax, hqy⟩

theorem LowerData.narrow_box (p : LowerData a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hB : InTriangle (X 1) (b, 0) (c, 0) (X 0)) :
    WithinBox .narrow (physical a h b c e f X) := by
  obtain ⟨harea, hratio, hratio', hqy⟩ := p.narrow_constraints hP hB
  obtain ⟨hc', hh'⟩ := floor_parts p.anchors harea
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  have hbmin : 287/1000 ≤ b := by
    nlinarith only [hratio, mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 313/1000)]
  have hbmax : b ≤ 297/500 := by
    linarith only [hratio', mul_le_mul_of_nonneg_left hc.le (by norm_num : (0:ℝ) ≤ 297/500)]
  obtain ⟨ha', hamax, hcoord, hpx, hqymax, hu, hv⟩ :=
    mixed_common p hP hQ (by norm_num) hbmin hbmax (by norm_num)
  have hq : 9/23 ≤ (X 0).2 := by
    nlinarith only [hqy, mul_le_mul_of_nonneg_right
      (show c-b ≤ 1-287/1000 by linarith only [hc,hbmin]) (p.square 0).2.2.1]
  obtain ⟨humax, hvmax, _, _⟩ := central_coordinate_constraints p.anchors p.clearance 1 hQ
  obtain ⟨_, _, hemax, hfmax⟩ := exterior_anchor_bounds p.anchors p.clearance
  norm_num at ha' hcoord hpx hqymax hu hv humax hvmax hemax hfmax
  intro i
  fin_cases i <;> norm_num [physical, Box.lo, Box.hi, Box.lower, Box.upper]
  exacts [⟨ha', hamax⟩, ⟨hbmin, hbmax⟩, ⟨hc', hc.le⟩, ⟨ha'.trans hae, hemax⟩,
    ⟨hbmin.trans hbf, hfmax⟩, ⟨hh', hh.le⟩, ⟨(hcoord 0).1, hpx⟩, ⟨hq, hqymax⟩, ⟨hu, humax⟩,
    ⟨hv, hvmax⟩, ⟨(hcoord 2).1, (p.square 2).2.1⟩, ⟨(hcoord 2).2, (p.square 2).2.2.2⟩,
    ⟨(hcoord 3).1, (p.square 3).2.1⟩, ⟨(hcoord 3).2, (p.square 3).2.2.2⟩]


theorem Placement.diagonal_sums (p : Placement a h b c e f X u) (B : Box)
    (hr : (B.rho : ℝ) ≤ h*c) :
    (B.rho : ℝ) + 93/1000 ≤ (X 2).1 + (X 2).2 ∧
    (B.rho : ℝ) + 93/1000 ≤ (X 3).1 + (X 3).2 ∧
    (X 0).1 + (X 0).2 ≤ (1 - 93/1000)/(B.rho : ℝ) ∧
    (X 1).1 + (X 1).2 ≤ (1 - 93/1000)/(B.rho : ℝ) :=
  p.lowerData.diagonal_sums B hr

theorem Placement.mixed_contact (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    (279/1000 : ℝ) ≤ b ∧ b ≤ 4283/6143 :=
  p.lowerData.mixed_contact hP hQ

theorem Placement.central_box (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .II) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    WithinBox .central (physical a h b c e f X) :=
  p.lowerData.central_box hP hQ

theorem Placement.mixed_box (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    WithinBox .mixed (physical a h b c e f X) :=
  p.lowerData.mixed_box hP hQ

theorem Placement.narrow_constraints (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InTriangle (X 1) (b, 0) (c, 0) (X 0)) :
    (91977/100000 : ℝ) ≤ h*c ∧ (313/1000)*c ≤ b ∧
      b ≤ (297/500)*c ∧ 3*(93/1000) ≤ (c-b)*(X 0).2 :=
  p.lowerData.narrow_constraints hP hQ

theorem Placement.narrow_box (p : Placement a h b c e f X u)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hB : InTriangle (X 1) (b, 0) (c, 0) (X 0)) :
    WithinBox .narrow (physical a h b c e f X) :=
  p.lowerData.narrow_box hP hQ hB

end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
