module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportContact
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleBounds

/-!
# Conditional bottom and left bounds for the four EC cuts
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)
local notation "κ" => ((933 : ℝ) / 125)
local notation "γ" => ((4427 : ℝ) / 500)

theorem ebc_of_zero (F : Frame) (he : ECCut.holds F .zero) : γ*σ ≤ F.b+F.l*(1-F.b) := by
  obtain ⟨hy,hz,hx⟩ := he
  have fl : τ ≤ minTriangleArea ![F.E,F.B,F.C,F.X,F.Y,F.Z] :=
    min_sub F.floor _ ![1,2,3,4,5,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have X := center_below_ec F 0 hx
  have Y := center_below_ec F 1 hy
  have Z := center_below_ec F 2 hz
  have lo := occupied_three (Or.inl X) (Or.inl Y) (Or.inl Z) fl
  rwa [abs_of_pos (inTri_pos X), e_b_c_formula] at lo

theorem ebc_of_one (F : Frame) (he : ECCut.holds F .one) : κ*σ ≤ F.b+F.l*(1-F.b) := by
  obtain ⟨-,hz,hx⟩ := he
  have fl : τ ≤ minTriangleArea ![F.E,F.B,F.C,F.X,F.Z] :=
    min_sub F.floor _ ![1,2,3,4,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have X := center_below_ec F 0 hx
  have Z := center_below_ec F 2 hz
  have lo := occupied_two (Or.inl X) (Or.inl Z) fl
  rwa [abs_of_pos (inTri_pos X), e_b_c_formula] at lo

def Cell.cutBottom (cell : Cell) (ec : ECCut) : ℝ :=
  match ec, cell with
  | .zero, .middle => 344/1000
  | .one, .middle => 164/1000
  | .one, _ => 21/100
  | _, c => c.bFloor

def Cell.cutLeft (cell : Cell) (ec : ECCut) : ℝ :=
  match ec, cell with
  | .zero, .middle => 674/1000
  | .one, .middle => 435/1000
  | .one, _ => 559/1000
  | _, c => c.leftFloor

def Cell.cutLeftCap (cell : Cell) (ec : ECCut) : ℝ :=
  match ec with
  | .two => 1-κ*σ
  | .three => 1-γ*σ
  | _ => cell.leftCap

def Cell.cutEmpty (cell : Cell) (ec : ECCut) : Bool :=
  match ec, cell with
  | .three, _ | .two, .lower | .two, .upper => true
  | _, _ => false

structure CutBounds (F : Frame) (c : Cell) (ec : ECCut) : Prop where
  key : ec = .zero → c = .middle
  bottom : c.cutBottom ec ≤ F.b
  left : c.cutLeft ec ≤ F.l
  left_cap : F.l ≤ c.cutLeftCap ec

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

private theorem outer_zero_false {cell : Cell} (H : CellPlacement N cell) (outer : cell ≠ .middle)
    (he : ECCut.holds F .zero) : False := by
  have bc := support_b_cap H
  have lc := (contact_bounds H).left_cap
  have low := ebc_of_zero F he
  cases cell
  · have p := mul_le_mul_of_nonneg_right lc.le (sub_nonneg.mpr F.bottom_lt.le)
    norm_num [Cell.leftCap] at p
    norm_num [Cell.omegaFloor] at bc
    linarith only [p,bc,low]
  · exact outer rfl
  · have p := mul_le_mul_of_nonneg_right lc.le (sub_nonneg.mpr F.bottom_lt.le)
    norm_num [Cell.leftCap] at p
    norm_num [Cell.omegaFloor] at bc
    linarith only [p,bc,low]

theorem cut_zero (H : CellPlacement N .middle) (he : ECCut.holds F .zero) :
    (344/1000 : ℝ) ≤ F.b ∧ (674/1000 : ℝ) ≤ F.l := by
  have eb := ebc_of_zero F he
  have bmax := support_b_cap H
  constructor
  · have q : (1-F.l)*(1-F.b) ≤ 1-γ*σ := by linarith only [eb]
    have p := mul_le_mul_of_nonneg_right q F.bottom_pos.le
    have v := mul_le_mul_of_nonneg_right F.bq_floor (sub_nonneg.mpr F.bottom_lt.le)
    nlinarith only [p,v]
  · by_contra! h
    have p := mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr F.bottom_lt.le)
    norm_num [Cell.omegaFloor] at bmax
    linarith only [p,bmax,eb]

private theorem cut_one (H : CellPlacement N cell) (he : ECCut.holds F .one) :
    cell.cutBottom .one ≤ F.b ∧ cell.cutLeft .one ≤ F.l := by
  have eb := ebc_of_one F he
  have bmax := support_b_cap H
  have llo : cell.cutLeft .one ≤ F.l := by
    by_contra! h
    have p := mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr F.bottom_lt.le)
    cases cell <;> norm_num [Cell.cutLeft,Cell.omegaFloor] at p bmax <;> linarith only [p,bmax,eb]
  have b := bottom_from_left F llo
  refine ⟨?_,llo⟩
  cases cell <;> norm_num [Cell.cutLeft,Cell.cutBottom] at b ⊢ <;> linarith only [b]

theorem support_cut_bounds (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F) :
    CutBounds F cell ec := by
  have c := contact_bounds H
  cases ec
  · have hm : cell = .middle := by
      by_contra hn
      exact outer_zero_false H hn he
    subst cell
    obtain ⟨b,l⟩ := cut_zero H he
    exact ⟨fun _ => rfl,b,l,c.left_cap.le⟩
  · obtain ⟨b,l⟩ := cut_one H he
    exact ⟨(fun h => by cases h),b,l,c.left_cap.le⟩
  · exact ⟨(fun h => by cases h),c.bottom.le,c.left.le,triangle_E2_contact F he⟩
  · exact ⟨(fun h => by cases h),c.bottom.le,c.left.le,triangle_E3_contact F he⟩

theorem support_ebh_cap (H : CellPlacement N cell) {ec : ECCut} (he : ec.holds F)
    (hempty : cell.cutEmpty ec = true) : sarea F.E F.B F.H < 3*σ := by
  have cut := support_cut_bounds H ec he
  have h := (contact_bounds H).contact
  have bk := contact_product_bound H
  have a := mul_le_mul_of_nonneg_left (sub_le_sub h cut.bottom) F.left_pos.le
  rw [eb_area]
  have p (hn : 0 ≤ cell.contactCap-cell.cutBottom ec) :=
    mul_le_mul_of_nonneg_left cut.left_cap hn
  cases ec <;> cases cell <;> norm_num [Cell.cutEmpty] at hempty
  all_goals have b := p (by norm_num [Cell.contactCap,Cell.cutBottom,Cell.contactRoughCap,Cell.hgcCost,Cell.bFloor])
  all_goals
    norm_num [Cell.bkBound,Cell.heightFactor,Cell.omegaFloor,Cell.hgcCost,Cell.contactCap,
      Cell.cutBottom,Cell.cutLeftCap,Cell.contactRoughCap,Cell.bFloor] at bk a b
    linarith only [bk,a,b]

theorem support_ehr (H : CellPlacement N cell) {ec : ECCut} (he : ec.holds F)
    (hempty : cell.cutEmpty ec = true) : 0 < sarea F.E F.H F.R := by
  have nz := F.cloud_nonzero 1 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change sarea F.E F.H F.R ≠ 0 at nz
  rcases nz.lt_or_gt with neg | pos
  · have bh : 0 < sarea F.B F.H F.R := by
      cases cell
      · exact H.physical.1.1
      · exact H.physical.1.1
      · have hp : InTriangle F.R F.C F.H F.G :=
          ⟨H.physical.1.2.2,H.physical.1.1,H.physical.1.2.1⟩
        have q := (contact_areas H).bhg
        exact line_positive hp (by rw [sarea_cycle F.C F.B F.H]; exact F.right_ccw 0)
          (by rw [sarea_self₂₃]) (by norm_num [Cell.bhgCost] at q; exact q.trans' (by norm_num))
    have col : InTriangle F.R F.E F.B F.H := ⟨eb_right F 2,bh,by rw [sarea_swap₁₂]; exact neg_pos.mpr neg⟩
    have cost := F.fan_cost 1 2 7 9 col
    exact ((support_ebh_cap H he hempty).not_ge cost).elim
  · exact pos

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
