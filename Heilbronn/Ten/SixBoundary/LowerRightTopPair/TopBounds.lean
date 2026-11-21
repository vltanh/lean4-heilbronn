module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.InitialSigns

/-! The top-container cost and the inner-point coordinate caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open Cover
open LowerUpperPairSide (refine_floor)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "E" => ((1,e) : Point)
local notation "F" => ((f,1) : Point)
local notation "R" => X 2
local notation "T" => X 3
local notation "s" => (93/1000 : ℝ)
local notation "Ω" => (1-e)*(1-f)

def topCost (positive : Bool) : ℝ := if positive then 4*s else 3*s

theorem Setting.top_inner (S : Setting a h b c e f X) (ht : sarea F R T < 0) :
    InTriangle T E R F :=
  ⟨S.top_order,by rw [sarea_swap₁₂]; exact neg_pos.mpr ht,S.topS.1⟩

theorem Setting.top_cost (S : Setting a h b c e f X) (positive : Bool)
    (ht : OrientHolds positive (sarea F R T)) : topCost positive ≤ Ω := by
  rcases S.top_alternatives with ⟨hi,hc⟩ | ⟨hq,hc⟩
  · cases positive
    · exact hc
    · change 0 < sarea F R T at ht
      rw [sarea_swap₁₂] at ht
      linarith only [ht,hi.2.1]
  · cases positive
    · change sarea F R T < 0 at ht
      have hq' := hq.2.1
      rw [sarea_cycle F R T] at hq'
      exact (not_lt_of_ge hq'.le ht).elim
    · exact hc

theorem Setting.top_area_bound (S : Setting a h b c e f X) {Y : Point} (hY : Y ∈ unitSquare) :
    sarea F E Y ≤ Ω := by
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  unfold sarea
  nlinarith only [mul_nonneg (sub_nonneg.mpr (heh.trans_lt hh).le) (sub_nonneg.mpr hY.2.1),
    mul_nonneg (sub_nonneg.mpr (hfc.trans_lt hc).le) (sub_nonneg.mpr hY.2.2.2)]

theorem Setting.topR_clearance (S : Setting a h b c e f X) : s ≤ sarea F E R := by
  have hb := S.domain.abs_clearance (a := 4) (b := 3) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea F E R| at hb
  rwa [abs_of_pos S.topR.1] at hb

theorem Setting.topS_clearance (S : Setting a h b c e f X) : s ≤ sarea F E T := by
  have hb := S.domain.abs_clearance (a := 4) (b := 3) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea F E T| at hb
  rwa [abs_of_pos S.topS.1] at hb

theorem Setting.topR_occupied (S : Setting a h b c e f X) (ht : sarea F R T < 0) :
    3*s ≤ sarea F E R := by
  have hi := S.top_inner ht
  have hb := S.domain.triangle_cost (a := 3) (b := 8) (c := 4) (ps := [9])
    (by decide) (by decide) (by decide) (fun j hj => by
      simp only [List.mem_singleton] at hj
      subst j
      exact Or.inl hi)
  change (↑(OneCorner.Pentagon.triangleCost 1) : ℝ) ≤ |sarea E R F| at hb
  rw [abs_of_pos (inTri_pos hi),sarea_cycle F E R] at hb
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ] at hb ⊢
  exact hb

theorem Setting.top_right_budget (S : Setting a h b c e f X) {cost : ℝ} (hcost : cost ≤ e*(1-b)) :
    Ω ≤ 1-b-cost := by
  obtain ⟨_,_,hh,_,_,_,_,heh,hbf,_⟩ := S.anchors
  nlinarith only [hcost,mul_nonneg (sub_nonneg.mpr hbf) (sub_nonneg.mpr (heh.trans_lt hh).le)]

theorem Setting.inner_caps (S : Setting a h b c e f X) (hT : InTriangle T E R F)
    {E₀ F₀ : ℝ} (hE₀ : E₀ ≤ e) (hF₀ : F₀ ≤ f) :
    T.1 ≤ 1-s/(1-E₀) ∧ T.2 ≤ 1-s/(1-F₀) := by
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  obtain ⟨x,y,z,hx,hy,hz,hs,he⟩ := exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle hT)
  have hline (Y Z : Point) : sarea Y Z T = x*sarea Y Z E+y*sarea Y Z R+z*sarea Y Z F := by
    rw [he]
    unfold sarea
    dsimp only
    linear_combination (Y.2*Z.1-Y.1*Z.2)*hs
  have hp := S.domain.abs_clearance (a := 8) (b := 4) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq := S.domain.abs_clearance (a := 3) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea R F T| at hp
  change s ≤ |sarea E R T| at hq
  rw [abs_of_pos hT.2.1,hline R F] at hp
  rw [abs_of_pos hT.1,hline E R] at hq
  simp only [sarea_self₁₃,sarea_self₂₃,mul_zero,add_zero,← sarea_cycle R F E] at hp
  simp only [sarea_self₁₃,sarea_self₂₃,mul_zero,zero_add,sarea_cycle F E R] at hq
  have hTₓ := congrArg Prod.fst he
  have hTᵧ := congrArg Prod.snd he
  dsimp only at hTₓ hTᵧ
  have hdx : z*(1-f) ≤ 1-T.1 := by
    nlinarith only [hTₓ,hs,mul_nonneg hy (sub_nonneg.mpr (S.free_open 2).2.1.le)]
  have hdy : x*(1-e) ≤ 1-T.2 := by
    nlinarith only [hTᵧ,hs,mul_nonneg hy (sub_nonneg.mpr (S.free_open 2).2.2.2.le)]
  have hE₁ := heh.trans_lt hh
  have hF₁ := hfc.trans_lt hc
  have hbound := S.top_area_bound (S.free_open 2).mem
  have hx₁ : s ≤ (1-e)*(1-T.1) := by
    calc
      s ≤ z*sarea F E R := hq
      _ ≤ z*Ω := mul_le_mul_of_nonneg_left hbound hz
      _ = (1-e)*(z*(1-f)) := by ring
      _ ≤ (1-e)*(1-T.1) := mul_le_mul_of_nonneg_left hdx (sub_nonneg.mpr hE₁.le)
  have hy₁ : s ≤ (1-f)*(1-T.2) := by
    calc
      s ≤ x*sarea F E R := hp
      _ ≤ x*Ω := mul_le_mul_of_nonneg_left hbound hx
      _ = (1-f)*(x*(1-e)) := by ring
      _ ≤ (1-f)*(1-T.2) := mul_le_mul_of_nonneg_left hdy (sub_nonneg.mpr hF₁.le)
  have hx₂ := refine_floor (sub_pos.mpr (hE₀.trans_lt hE₁)) (sub_le_sub_left hE₀ 1)
    (sub_nonneg.mpr (S.free_open 3).2.1.le) hx₁
  have hy₂ := refine_floor (sub_pos.mpr (hF₀.trans_lt hF₁)) (sub_le_sub_left hF₀ 1)
    (sub_nonneg.mpr (S.free_open 3).2.2.2.le) hy₁
  constructor <;> linarith only [hx₂,hy₂]

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
