module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Interior
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.CoarseBox
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.LowerPlacement

/-! The fixed rational box in the lower-upper side-pair proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

open IntervalCertificate
open LowerUpperPairSide (physical central_coordinate_floor)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "s" => (93/1000 : ℝ)
local notation "α" => (1037/10000 : ℝ)
local notation "P" => X 0
local notation "Q" => X 1
local notation "R" => X 2
local notation "T" => X 3
local notation "E" => ((1,e) : Point)
local notation "C" => ((c,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "phys" => physical a h b c e f X

theorem Setting.a_floor (p : Setting a h b c e f X) : 930/5123 ≤ a := by
  obtain ⟨ha,_⟩ := lower_ear_bounds p.anchors p.clearance
  have hb := (lower_contacts_gt p.anchors p.clearance).2
  have hh := mul_nonneg p.anchors.1.le
    (show 0 ≤ 77/125-α-(c-b) by linarith only [p.bottom_ceiling,hb])
  nlinarith only [ha,hh]

theorem Setting.a_ceiling (p : Setting a h b c e f X) : a ≤ 42883/71000 := by
  obtain ⟨_,hb⟩ := lower_ear_bounds p.anchors p.clearance
  have h : b*(h-a) ≤ (213/907)*(1-a) := by
    obtain ⟨_,hah,hh,hb,_,_,_,_,_,_⟩ := p.anchors
    exact mul_le_mul p.bottom_contact_bound (sub_le_sub_right hh.le a)
      (sub_pos.mpr hah).le (by norm_num)
  linarith only [hb,h]

theorem Setting.ordinate_floor (p : Setting a h b c e f X) (i : Fin 4) :
    930/5123 ≤ (X i).2 := by
  have hB := (lower_contacts_gt p.anchors p.clearance).2
  have h := (free_span_clearance_closed p.anchors p.clearance i (p.square i)).2
  have hspan : c-b ≤ 77/125-α := by linarith only [p.bottom_ceiling,hB]
  nlinarith only [h,mul_le_mul_of_nonneg_right hspan (p.square i).2.2.1]

theorem Setting.abscissa_floor (p : Setting a h b c e f X) (i : Fin 4) :
    476439/4193000 ≤ (X i).1 := by
  have hx := (free_span_clearance_closed p.anchors p.clearance i (p.square i)).1
  have hspan : h-a ≤ 1-930/5123 := by linarith only [p.anchors.2.2.1,p.a_floor]
  nlinarith only [hx,mul_le_mul_of_nonneg_right hspan (p.square i).1]

theorem Setting.lower_contact_floors (S : Setting a h b c e f X) :
    135501/250000 ≤ c ∧ 135501/154000 ≤ h := by
  obtain ⟨ha,hah,hh,hb,hbc,_,_,_,_,_⟩ := S.anchors
  exact ⟨by nlinarith only [S.lower_cost,mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hh.le)],
    by nlinarith only [S.lower_cost,mul_le_mul_of_nonneg_left S.bottom_ceiling (ha.trans hah).le]⟩

theorem Setting.outer_ordinate_ceiling (S : Setting a h b c e f X) : R.2 ≤ 34100593/114499000 := by
  have hU := S.outer_area.trans S.outer_area_le
  have hnon := sub_nonneg.mpr (SidePairCases.right_signs S.anchors (S.square 2) S.outerR).2.1.le
  have hc := mul_le_mul_of_nonneg_right (sub_le_sub_left S.lower_contact_floors.1 1) hnon
  nlinarith only [hU,hc,S.right_ceiling]

theorem Setting.lower_floors (S : Setting a h b c e f X) :
    669321/5123000 ≤ P.1 ∧ 562929/2582888 ≤ P.2 ∧ P.1+P.2 ≤ 1-s/(77/125) := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := S.anchors
  obtain ⟨hAC,hHB⟩ := S.lower_central
  have clear (i j : ℕ) (hi : i < 10) (hj : j < 10) (hi₆ : i ≠ 6) (hj₆ : j ≠ 6) (hij : i ≠ j)
      (hij' : 0 < sarea (LowerUpperPairSide.pointAt a h b c e f X i)
        (LowerUpperPairSide.pointAt a h b c e f X j) P) :
      s ≤ sarea (LowerUpperPairSide.pointAt a h b c e f X i)
        (LowerUpperPairSide.pointAt a h b c e f X j) P := by
    have he := S.domain.abs_clearance (a := i) (b := j) (c := 6) hi hj (by decide) hij hj₆ hi₆
    change s ≤ |sarea (LowerUpperPairSide.pointAt a h b c e f X i)
      (LowerUpperPairSide.pointAt a h b c e f X j) P| at he
    rwa [abs_of_pos hij'] at he
  have h₁ : s ≤ sarea (0,a) C P := clear 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) hAC
  have h₂ : s ≤ sarea H (b,0) P := clear 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) hHB
  have h₃ : s ≤ sarea C H P := clear 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) S.lower.2.2.2
  unfold sarea at h₁ h₂ h₃
  have hx : s*(c+b) ≤ h*(c-b)*P.1 := by
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (hb.trans hbc).le,mul_le_mul_of_nonneg_left h₃ hb.le]
  have hy : s*(h+a) ≤ c*(h-a)*P.2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (ha.trans hah).le,mul_le_mul_of_nonneg_left h₃ ha.le]
  have hp := central_coordinate_floor hh.le S.bottom_ceiling (lower_contacts_gt S.anchors S.clearance).2.le
    (by norm_num : 0 ≤ α) hbc zero_lt_one (S.square 0).1 hx
  have hq := central_coordinate_floor S.bottom_ceiling hh.le S.a_floor (by norm_num) hah (by norm_num)
    (S.square 0).2.2.1 hy
  have hpq : s ≤ (h*c)*(1-(P.1+P.2)) := by
    nlinarith only [h₃,mul_nonneg (mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hc.le)) (S.square 0).1,
      mul_nonneg (mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hh.le)) (S.square 0).2.2.1]
  have hpos := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hpq) (mul_nonneg (ha.trans hah).le (hb.trans hbc).le)
  have hhc : h*c ≤ 77/125 := by
    nlinarith only [S.bottom_ceiling,mul_nonneg (sub_nonneg.mpr hh.le) (hb.trans hbc).le]
  have hs := mul_le_mul_of_nonneg_right hhc hpos.le
  norm_num at hp hq ⊢
  exact ⟨hp,hq,by nlinarith only [hpq,hs]⟩

theorem Setting.upper_caps (S : Setting a h b c e f X) : Q.1 ≤ 907/1000 ∧ Q.2 ≤ 907/1000 := by
  obtain ⟨ha,_,hh,hb,_,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hCE := S.domain.abs_clearance (a := 2) (b := 3) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEF := S.domain.abs_clearance (a := 3) (b := 4) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEH := S.domain.abs_clearance (a := 3) (b := 5) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea C E Q| at hCE
  change s ≤ |sarea E (f,1) Q| at hEF
  change s ≤ |sarea E H Q| at hEH
  rw [abs_of_pos S.upper.2.1] at hCE
  rw [abs_of_pos S.upper.2.2.1] at hEF
  rw [abs_of_pos S.upper_in_HCE.2.2] at hEH
  unfold sarea at hCE hEF hEH
  constructor
  · rcases le_total Q.2 e with hy | hy
    · nlinarith only [hCE,mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hy),
        mul_nonneg (sub_nonneg.mpr (heh.trans_lt hh).le) (sub_nonneg.mpr (S.square 1).2.1)]
    · nlinarith only [hEF,mul_nonneg (sub_nonneg.mpr (hfc.trans_lt hc).le) (sub_nonneg.mpr hy),
        mul_nonneg (ha.trans_le hae).le (sub_nonneg.mpr (S.square 1).2.1)]
  · nlinarith only [hEH,hh,mul_nonneg (sub_nonneg.mpr heh) (S.square 1).1]

theorem Setting.fan_clearance (S : Setting a h b c e f X) :
    s ≤ sarea C R T ∧ s ≤ sarea R E T ∧ s ≤ sarea E C T := by
  have hCR := S.domain.abs_clearance (a := 2) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRE := S.domain.abs_clearance (a := 8) (b := 3) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEC := S.domain.abs_clearance (a := 3) (b := 2) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea C R T| at hCR
  change s ≤ |sarea R E T| at hRE
  change s ≤ |sarea E C T| at hEC
  rw [abs_of_pos S.innerS.2.1] at hCR
  rw [abs_of_pos S.innerS.2.2] at hRE
  rw [abs_of_pos S.innerS.1] at hEC
  exact ⟨hCR,hRE,hEC⟩

theorem Setting.fan_ceiling (S : Setting a h b c e f X) :
    sarea C R T ≤ 31/200 ∧ sarea R E T ≤ 31/200 ∧ sarea E C T ≤ 31/200 := by
  obtain ⟨h₁,h₂,h₃⟩ := S.fan_clearance
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,S.outer_ceiling,sarea_add_sarea_add_sarea E C R T]

theorem Setting.inner_coordinates (S : Setting a h b c e f X) :
    5*c+3+3*R.1 ≤ 11*T.1 ∧ 11*T.1 ≤ 3*c+5+3*R.1 ∧
      3*e+3*R.2 ≤ 11*T.2 ∧ 11*T.2 ≤ 5*e+3*R.2 := by
  obtain ⟨hCR,hRE,hEC⟩ := S.fan_clearance
  obtain ⟨x,y,z,hx,hy,hz,hSum,hT,_⟩ :=
    SidePair.barycentric_reservations S.innerS hCR hRE hEC S.outer_ceiling.le
  obtain ⟨hr,hw,_,_,_,_,_⟩ := SidePairCases.right_signs S.anchors (S.square 2) S.outerR
  have h₁ := congrArg Prod.fst hT
  have h₂ := congrArg Prod.snd hT
  norm_num at h₁ h₂
  obtain ⟨ha,_,_,_,_,hc,hae,_,_,_⟩ := S.anchors
  have he := ha.trans_le hae
  have hx' : 0 ≤ 11*x-3 := by linarith only [hx]
  have hy' : 0 ≤ 11*y-3 := by linarith only [hy]
  have hz' : 0 ≤ 11*z-3 := by linarith only [hz]
  refine ⟨?_,?_,?_,?_⟩
  · have haux := congrArg (fun u => c*u) hSum
    nlinarith only [h₁, haux, mul_nonneg hx' (sub_nonneg.mpr hc.le),mul_nonneg hz' (sub_pos.mpr hr).le]
  · nlinarith only [h₁,hSum,mul_nonneg hy' (sub_nonneg.mpr hc.le),
      mul_nonneg hz' (sub_nonneg.mpr (S.square 2).2.1)]
  · nlinarith only [h₂,mul_nonneg hx' he.le,mul_nonneg hz' (S.square 2).2.2.1]
  · have haux := congrArg (fun u : ℝ => e*u) hSum
    nlinarith only [h₂,haux,mul_nonneg hy' he.le,mul_nonneg hz' (sub_nonneg.mpr hw.le)]

def fixedBox : Box :=
  [(930/5123,42883/71000),(1037/10000,213/907),(135501/250000,77/125),(6940/8963,907/1000),
    (1037/10000,77/125),(135501/154000,1),(669321/5123000,815005/1291444),
    (562929/2582888,35422301/49308875),(476439/4193000,907/1000),(930/5123,907/1000),
    (183/200,1),(930/5123,34100593/114499000),(422751/550000,1231/1375),
    (131667630/505091939,77694343/157436125)]

theorem Setting.fixed_box (S : Setting a h b c e f X) : fixedBox.Holds phys := by
  obtain ⟨_,_,hh,_,_,_,_,_,hbf,hfc⟩ := S.anchors
  obtain ⟨hp,hq,hs⟩ := S.lower_floors
  obtain ⟨hj₁,hj₂,hk₁,hk₂⟩ := S.inner_coordinates
  have hp₁ : P.1 ≤ 815005/1291444 := by linarith only [hs,hq]
  have hq₁ : P.2 ≤ 35422301/49308875 := by linarith only [hs,hp]
  have hj₀ : 422751/550000 ≤ T.1 := by linarith only [hj₁,S.outer_projection,S.lower_contact_floors.1]
  have hj₁' : T.1 ≤ 1231/1375 := by linarith only [hj₂,S.bottom_ceiling,(S.square 2).2.1]
  have hk₀ : 131667630/505091939 ≤ T.2 := by linarith only [hk₁,S.e_floor,S.ordinate_floor 2]
  have hk₁' : T.2 ≤ 77694343/157436125 := by linarith only [hk₂,S.right_ceiling,S.outer_ordinate_ceiling]
  intro i
  by_cases hi : i < 14
  · interval_cases i <;> norm_num [Box.lower,Box.upper,fixedBox,physical]
    · exact ⟨S.a_floor,S.a_ceiling⟩
    · exact ⟨(lower_contacts_gt S.anchors S.clearance).2.le,S.bottom_contact_bound⟩
    · exact ⟨S.lower_contact_floors.1,S.bottom_ceiling⟩
    · exact ⟨S.e_floor,S.right_ceiling⟩
    · exact ⟨(lower_contacts_gt S.anchors S.clearance).2.le.trans hbf,hfc.trans S.bottom_ceiling⟩
    · exact ⟨S.lower_contact_floors.2,hh.le⟩
    · exact ⟨hp,hp₁⟩
    · exact ⟨hq,hq₁⟩
    · exact ⟨S.abscissa_floor 1,S.upper_caps.1⟩
    · exact ⟨S.ordinate_floor 1,S.upper_caps.2⟩
    · exact ⟨S.outer_projection,(S.square 2).2.1⟩
    · exact ⟨S.ordinate_floor 2,S.outer_ordinate_ceiling⟩
    · exact ⟨hj₀,hj₁'⟩
    · exact ⟨hk₀,hk₁'⟩
  · have hnone : fixedBox[i]? = none := List.getElem?_eq_none (by simpa [fixedBox] using Nat.le_of_not_lt hi)
    rw [Box.lower,Box.upper,List.getD_eq_getElem?_getD,hnone]
    obtain ⟨j,rfl⟩ : ∃ j, i = j+14 := ⟨i-14,by omega⟩
    simp [physical]

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
