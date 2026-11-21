module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Barycentric
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Boxes

/-! The original coordinate box for the literal upper/side-pair/top tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

open TwoLowerSide (physical)
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)

theorem Placement.upper_coordinates (p : Placement a h b c e f X)
    (i : Fin 4) (hi : InCell a h b c e f (X i) .upper) :
    (X i).1 ≤ 907/1000 ∧ (X i).2 ≤ 907/1000 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hCE := anchor_free_area_ge p.clearance 3 4 (by decide) (by decide) (by decide) i
  have hEF := anchor_free_area_ge p.clearance 4 5 (by decide) (by decide) (by decide) i
  have hFH := anchor_free_area_ge p.clearance 5 1 (by decide) (by decide) (by decide) i
  change 93/1000 ≤ |sarea (c,0) (1,e) (X i)| at hCE
  change 93/1000 ≤ |sarea (1,e) (f,1) (X i)| at hEF
  change 93/1000 ≤ |sarea (f,1) (0,h) (X i)| at hFH
  have gce : 0 < sarea (c,0) (1,e) (X i) := hi.2.1
  have gef : 0 < sarea (1,e) (f,1) (X i) := hi.2.2.1
  have gfh : 0 < sarea (f,1) (0,h) (X i) := hi.2.2.2
  rw [abs_of_pos gce] at hCE
  rw [abs_of_pos gef] at hEF
  rw [abs_of_pos gfh] at hFH
  unfold sarea at hCE hEF hFH
  constructor
  · rcases le_total (X i).2 e with hy | hy
    · nlinarith only [hCE,mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hy),
        mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr (p.square i).2.1)]
    · nlinarith only [hEF,mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr hy),
        mul_nonneg he.le (sub_nonneg.mpr (p.square i).2.1)]
  · rcases le_total (X i).1 f with hx | hx
    · nlinarith only [hFH,mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hx),
        mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr (p.square i).2.2.2)]
    · nlinarith only [hEF,mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hx),
        mul_nonneg hf.le (sub_nonneg.mpr (p.square i).2.2.2)]

def originalLower : Fin 14 → ℚ :=
  ![30/163,1037/10000,93/250,6940/8963,1037/10000,6940/8963,
    15159/133000,30/163,10433441/20230000,7870/8963,23/25,30/163,
    381/550,4200330/16070659]

def originalUpper : Fin 14 → ℚ :=
  ![119579/203000,203/897,609/1000,897/1000,1189441/2023000,1,
    907/1000,907/1000,1,1,1,71079/157000,9827/11000,458691/863500]

theorem Placement.e_floor (p : Placement a h b c e f X) : 6940/8963 ≤ e := by
  have hB := (lower_contacts_gt p.anchors p.clearance).2
  have he : 0 ≤ e := (p.anchors.1.trans_le p.anchors.2.2.2.2.2.2.1).le
  nlinarith only [p.side_support,mul_nonneg he (sub_nonneg.mpr hB.le)]

theorem Placement.c_floor (p : Placement a h b c e f X) : 93/250 ≤ c := by
  have hh := p.anchors.2.2.1
  have hc : 0 < c := p.anchors.2.2.2.1.trans p.anchors.2.2.2.2.1
  nlinarith only [p.lower_diagonal_area,mul_nonneg hc.le (sub_nonneg.mpr hh.le)]

theorem Placement.a_floor (p : Placement a h b c e f X) : 30/163 ≤ a := by
  obtain ⟨ha,_⟩ := lower_ear_bounds p.anchors p.clearance
  have hb := (lower_contacts_gt p.anchors p.clearance).2
  have hh := mul_nonneg p.anchors.1.le
    (show 0 ≤ 609/1000-α-(c-b) by linarith only [p.bottom_ceiling,hb])
  nlinarith only [ha,hh]

theorem Placement.a_ceiling (p : Placement a h b c e f X) : a ≤ 119579/203000 := by
  obtain ⟨_,hb⟩ := lower_ear_bounds p.anchors p.clearance
  have h : b*(h-a) ≤ (203/897)*(1-a) := by
    obtain ⟨_,hah,hh,hb,_,_,_,_,_,_⟩ := p.anchors
    exact mul_le_mul p.bottom_contact_bound (sub_le_sub_right hh.le a)
      (sub_pos.mpr hah).le (by norm_num)
  linarith only [hb,h]

theorem Placement.ordinate_floor (p : Placement a h b c e f X) (i : Fin 4) :
    30/163 ≤ (X i).2 := by
  have hB := (lower_contacts_gt p.anchors p.clearance).2
  have h := (free_span_clearance_closed p.anchors p.clearance i (p.square i)).2
  have hspan : c-b ≤ 609/1000-α := by linarith only [p.bottom_ceiling,hB]
  nlinarith only [h,mul_le_mul_of_nonneg_right hspan (p.square i).2.2.1]

theorem Placement.abscissa_floor (p : Placement a h b c e f X) (i : Fin 4) :
    15159/133000 ≤ (X i).1 := by
  have hx := (free_span_clearance_closed p.anchors p.clearance i (p.square i)).1
  have hspan : h-a ≤ 1-30/163 := by linarith only [p.anchors.2.2.1,p.a_floor]
  nlinarith only [hx,mul_le_mul_of_nonneg_right hspan (p.square i).1]

theorem Placement.f_ceiling (p : Placement a h b c e f X) : f ≤ 1189441/2023000 := by
  have hF : f < 1 := p.anchors.2.2.2.2.2.2.2.2.2.trans_lt p.anchors.2.2.2.2.2.1
  have h := p.top_budget.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left p.e_floor 1)
    (sub_nonneg.mpr hF.le))
  nlinarith only [h]

theorem Placement.top_coordinate_floor (p : Placement a h b c e f X) :
    10433441/20230000 ≤ (X 1).1 ∧ 7870/8963 ≤ (X 1).2 := by
  have hb := (lower_contacts_gt p.anchors p.clearance).2
  have hf : α ≤ f := hb.le.trans p.anchors.2.2.2.2.2.2.2.2.1
  obtain ⟨hx,hy,hpx,hpy⟩ := p.top_costs
  refine ⟨?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right (sub_le_sub_left p.e_floor 1)
      (by linarith only [hx] : 0 ≤ (X 1).1-f)
    nlinarith only [hpx,hh,hf]
  · have hh := mul_le_mul_of_nonneg_right (sub_le_sub_left hf 1)
      (by linarith only [hy] : 0 ≤ (X 1).2-e)
    nlinarith only [hpy,hh,p.e_floor]

theorem Placement.outer_ordinate_ceiling (p : Placement a h b c e f X) :
    (X 2).2 ≤ 71079/157000 := by
  have hu := p.outer_area.trans p.outer_area_le
  have hw : 0 ≤ e-(X 2).2 :=
    (sub_pos.mpr (SidePairCases.right_signs p.anchors (p.square 2) p.outerR).2.1).le
  have h := mul_le_mul_of_nonneg_right (sub_le_sub_left p.c_floor 1) hw
  nlinarith only [hu,h,p.right_ceiling]

theorem Placement.initial_box (p : Placement a h b c e f X) :
    ∀ i, (originalLower i : ℝ) ≤ physical a h b c e f X i ∧
      physical a h b c e f X i ≤ (originalUpper i : ℝ) := by
  have hb := (lower_contacts_gt p.anchors p.clearance).2
  have hf : α ≤ f := hb.le.trans p.anchors.2.2.2.2.2.2.2.2.1
  have hh := p.e_floor.trans p.anchors.2.2.2.2.2.2.2.1
  obtain ⟨hp₁,hp₂⟩ := p.upper_coordinates 0 p.upperP
  obtain ⟨hq₁,hq₂⟩ := p.top_coordinate_floor
  obtain ⟨hjlo,hjhi,hklo,hkhi⟩ := p.inner_coordinates
  have hj : 381/550 ≤ (X 3).1 := by linarith only [hjlo,p.c_floor,p.outer_projection]
  have hj' : (X 3).1 ≤ 9827/11000 := by linarith only [hjhi,p.bottom_ceiling,(p.square 2).2.1]
  have hk : 4200330/16070659 ≤ (X 3).2 := by linarith only [hklo,p.e_floor,p.ordinate_floor 2]
  have hk' : (X 3).2 ≤ 458691/863500 := by linarith only [hkhi,p.right_ceiling,p.outer_ordinate_ceiling]
  intro i
  fin_cases i <;> norm_num [originalLower,originalUpper,physical]
  exacts [⟨p.a_floor,p.a_ceiling⟩,⟨hb.le,p.bottom_contact_bound⟩,⟨p.c_floor,p.bottom_ceiling⟩,
    ⟨p.e_floor,p.right_ceiling⟩,⟨hf,p.f_ceiling⟩,⟨hh,p.anchors.2.2.1.le⟩,
    ⟨p.abscissa_floor 0,hp₁⟩,⟨p.ordinate_floor 0,hp₂⟩,
    ⟨hq₁,(p.square 1).2.1⟩,⟨hq₂,(p.square 1).2.2.2⟩,
    ⟨p.outer_projection,(p.square 2).2.1⟩,⟨p.ordinate_floor 2,p.outer_ordinate_ceiling⟩,
    ⟨hj,hj'⟩,⟨hk,hk'⟩]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
