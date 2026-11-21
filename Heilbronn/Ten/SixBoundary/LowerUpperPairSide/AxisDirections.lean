module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Projection
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionCuts

/-! Projection orders and the improved gaps from the adjacent ears. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace

def axisDirections : List (Fin 7 × Fin 7 × Axis × Bool) :=
  [(0,3,.x,true),(0,4,.x,true),(0,4,.y,true),(0,5,.y,true),(1,4,.y,true),(1,5,.y,true),
   (2,4,.y,true),(2,5,.x,false),(2,5,.y,true),(2,6,.x,false),
   (3,5,.x,false),(3,5,.y,true),(3,6,.x,false),(4,6,.x,false)]

local notation "s" => (93/1000 : ℝ)
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "W" => pointAt a h b c e f X

theorem crossing_of_signs {tb : List SFact} (hs : AllHold (SFact.Holds W) tb) {u v : Fin 7}
    (huv : u < v) (hr : ∀ i : Fin 7, Bracket.read ((hullLabel i).val,7,8) tb = some (linePositive u v i)) :
    Crosses V (X 1) (X 2) u v := by
  refine ⟨huv,fun i => ?_⟩
  have hi := Bracket.read_sound hs (hr i)
  change OrientHolds (linePositive u v i) (sarea (W (hullLabel i).val) (X 1) (X 2)) at hi
  rw [pointAt_fin] at hi
  change OrientHolds (linePositive u v i) (sarea (V i) (X 1) (X 2)) at hi
  by_cases hh : u < i ∧ i ≤ v <;> simpa [hh,linePositive,OrientHolds] using hi

theorem centered_product_upper {l h a d g t : ℝ} (hl : l ≤ a) (ha : a ≤ h)
    (hg : 0 < g) (hd : g*|d| ≤ t) : a*d ≤ ((l+h)/2)*d+((h-l)/(2*g))*t := by
  have hw : 0 ≤ (h-l)/2 := by linarith only [hl,ha]
  have hc : |a-(l+h)/2| ≤ (h-l)/2 := abs_le.mpr ⟨by linarith only [hl],by linarith only [ha]⟩
  have ht : |d| ≤ t/g := (le_div_iff₀ hg).2 (by linarith only [hd])
  have hu : (a-(l+h)/2)*d ≤ (h-l)/2*(t/g) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hc ht (abs_nonneg _) hw)
  have he : (h-l)/2*(t/g) = (h-l)/(2*g)*t := by
    field_simp [hg.ne']
  rw [he] at hu
  linarith only [hu]

theorem Setting.right_location (S : Setting a h b c e f X) :
    c ≤ (X 3).1 ∧ (X 3).2 ≤ e ∧ s ≤ e*((X 3).1-c) := by
  obtain ⟨ha,_,_,_,_,hc,hae,_,_,_⟩ := S.anchors
  have hs := (mul_nonneg (sub_nonneg.mpr hc.le) (S.free_open 3).2.2.1.le)
  have h₁ : s ≤ e*((X 3).1-c) := by linarith only [hs,S.ear_bounds.cse]
  have hj := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le h₁) (ha.trans_le hae).le
  have hk := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le S.right_vertical_cost) (sub_nonneg.mpr hc.le)
  exact ⟨by linarith only [hj],by linarith only [hk],h₁⟩

set_option maxHeartbeats 0 in
theorem Setting.projection_order (S : Setting a h b c e f X) {u v : Fin 7} {i : Axis} {dir : Bool}
    (hd : (u,v,i,dir) ∈ axisDirections) : projectedGap V u v i dir 0 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  obtain ⟨hj,hk,_⟩ := S.right_location
  obtain ⟨hx,hx1,hy,hy1⟩ := S.free_open 3
  fin_cases u <;> fin_cases v <;> cases i <;> cases dir
  all_goals simp [axisDirections] at hd
  all_goals
    norm_num [projectedGap,Axis.coordinate,hull,hullLabel,cloud,max_le_iff,le_min_iff]
    repeat' constructor
    all_goals linarith only [ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc,hj,hk,hx,hx1,hy,hy1]

theorem Setting.side_gaps (S : Setting a h b c e f X) {bU eU cL : ℝ}
    (hbU : b ≤ bU) (heU : e ≤ eU) (hcL : cL ≤ c) :
    4*s/eU ≤ (X 3).1-b ∧ s/bU ≤ h-a ∧ s/(1-cL) ≤ e-(X 3).2 ∧ s/eU ≤ (X 3).1-f := by
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,_,_,hfc⟩ := S.anchors
  obtain ⟨hj,hk,hj'⟩ := S.right_location
  have he := (ha.trans_le hae).trans_le heU
  have hb' := hb.trans_le hbU
  have hc' := sub_pos.mpr (hcL.trans_lt hc)
  have hJ : 0 ≤ (X 3).1-b := sub_nonneg.mpr (hbc.le.trans hj)
  have hF : 0 ≤ (X 3).1-f := sub_nonneg.mpr (hfc.trans hj)
  have he' := ha.trans_le hae
  have hlow := mul_le_mul_of_nonneg_left (sub_le_sub_left hfc (X 3).1) he'.le
  refine ⟨(div_le_iff₀ he).2 ?_,(div_le_iff₀ hb').2 ?_,(div_le_iff₀ hc').2 ?_,(div_le_iff₀ he).2 ?_⟩
  · linarith only [S.ear_bounds.right_box_cost,mul_le_mul_of_nonneg_right heU hJ]
  · linarith only [S.ear_bounds.abh,mul_le_mul_of_nonneg_right hbU (sub_nonneg.mpr hah.le)]
  · linarith only [S.right_vertical_cost,mul_le_mul_of_nonneg_right (sub_le_sub_left hcL 1) (sub_nonneg.mpr hk)]
  · linarith only [hj',hlow,mul_le_mul_of_nonneg_right heU hF]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
