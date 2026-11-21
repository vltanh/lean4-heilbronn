module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Geometry
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Tables

/-! Coordinate enclosures and the affine lower-fan factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Nine.SixBoundary (transpose sarea_transpose)
open TopPair (top_position)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "α" => (841/1000 : ℝ)
local notation "δ" => (7750/17697 : ℝ)

private theorem drop_from_product {u t b t₁ b₁ k : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ t₁) (hb : b ≤ b₁) (hk : 0 ≤ k) (h : k ≤ t*(b-u)) :
    u ≤ b₁-k/t₁ := by
  have hg := nonneg_of_mul_nonneg_right (hk.trans h) ht
  have ht' := ht.trans_le ht₁
  have hdiv : k/t₁ ≤ b-u := (div_le_iff₀ ht').2
    (by nlinarith only [h,mul_le_mul_of_nonneg_right ht₁ hg])
  linarith only [hdiv,hb]

private theorem lower_from_product {u t t₁ k : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ t₁) (hu : 0 ≤ u) (h : k ≤ t*u) :
    k/t₁ ≤ u :=
  (div_le_iff₀ (ht.trans_le ht₁)).2 (by nlinarith only [h,mul_le_mul_of_nonneg_right ht₁ hu])

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "g" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint g
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

private theorem lower_coordinates {side : Bool} (S : Frame h c d f Y Z P Q R side)
    {h₁ c₁ : ℝ} (hh₁ : h ≤ h₁) (hc₁ : c ≤ c₁) :
    3*s/h₁ ≤ Y.1 ∧ Y.1 ≤ c₁-2*s/h₁ ∧ s/c₁ ≤ Y.2 ∧ Y.2 ≤ h₁-4*s/c₁ ∧
      s/h₁ ≤ Z.1 ∧ Z.1 ≤ c₁-4*s/h₁ ∧ s/c₁ ≤ Z.2 ∧ Z.2 ≤ h₁-2*s/c₁ := by
  have h := S.lower_slacks
  have hh := S.anchors.1.trans_le S.anchors.2.1
  have hc := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hY : Y ∈ unitSquare := S.square 0
  have hZ : Z ∈ unitSquare := S.square 1
  refine ⟨lower_from_product hh hh₁ hY.1 h.fan,drop_from_product hh hh₁ hc₁ (by norm_num) h.roomYx,
    lower_from_product hc hc₁ hY.2.2.1 h.Yy,drop_from_product hc hc₁ hh₁ (by norm_num) h.roomYy,
    lower_from_product hh hh₁ hZ.1 h.Zx,drop_from_product hh hh₁ hc₁ (by norm_num) ?_,
    lower_from_product hc hc₁ hZ.2.2.1 h.Zy,drop_from_product hc hc₁ hh₁ (by norm_num) h.roomZy⟩
  nlinarith only [h.roomYx,h.ray_gap]

theorem right_coordinates {T : Point} (hb : SideBox h c d f)
    (hs : T ∈ unitSquare) (hneg : s ≤ -sarea (c,0) (1,d) T) (hy : s ≤ c*T.2) :
    (95657/115500 : ℝ) ≤ T.1 ∧ T.1 ≤ 1 ∧ (s/α) ≤ T.2 ∧ T.2 ≤ 19843/51000 ∧
      s ≤ T.1-c ∧ s ≤ d-T.2 := by
  have hx : s ≤ d*(T.1-c) := by
    simp only [sarea] at hneg
    have hc : 0 ≤ 1-c := by linarith only [hb.c_high]
    nlinarith only [hneg,mul_nonneg hc hs.2.2.1]
  have hy' : s ≤ (1-c)*(d-T.2) := by
    simp only [sarea] at hneg
    nlinarith only [hneg,mul_nonneg hb.d_pos.le (sub_nonneg.mpr hs.2.1)]
  have hgap := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans hx) hb.d_pos
  have hgap' : 0 ≤ d-T.2 := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans hy')
    (by linarith only [hb.c_high])
  refine ⟨?_,hs.2.1,lower_from_product hb.c_pos hb.c_high hs.2.2.1 hy,?_,?_,?_⟩
  · have he := mul_le_mul_of_nonneg_right hb.d_range.2 hgap
    nlinarith only [hx,he,hb.c_low]
  · have he := mul_le_mul (show 1-c ≤ 1-ρ by linarith only [hb.c_low])
      (show d-T.2 ≤ 693/1000-T.2 by linarith only [hb.d_range.2]) hgap' (by norm_num : 0 ≤ 1-ρ)
    nlinarith only [hy',he]
  · nlinarith only [hx,mul_nonneg (show 0 ≤ 1-d by linarith only [hb.d_range.2]) hgap]
  · nlinarith only [hy',mul_nonneg hb.c_pos.le hgap']

theorem top_coordinates {T : Point} {value : ℝ} (hb : SideBox h c d f) (hs : T ∈ unitSquare)
    (hv : 0 ≤ value) (hcost : value ≤ sarea D T F) :
    s+value/(1-δ) ≤ T.1 ∧ T.1 ≤ 1 ∧ δ+value/(1-s) ≤ T.2 ∧ T.2 ≤ 1 ∧
      value ≤ T.1-f ∧ value ≤ T.2-d ∧ value ≤ (1-d)*(T.1-f) ∧ value ≤ (1-f)*(T.2-d) := by
  have h₁ : 0 < 1-d := by linarith only [hb.d_range.2]
  have h₂ : 0 < 1-f := by linarith only [hb.f_high]
  have hp : value ≤ (1-d)*(T.1-f) := by
    simp only [sarea] at hcost
    nlinarith only [hcost,mul_nonneg h₂.le (sub_nonneg.mpr hs.2.2.2)]
  have hq : value ≤ (1-f)*(T.2-d) := by
    simp only [sarea] at hcost
    nlinarith only [hcost,mul_nonneg h₁.le (sub_nonneg.mpr hs.2.1)]
  have hx := nonneg_of_mul_nonneg_right (hv.trans hp) h₁
  have hy := nonneg_of_mul_nonneg_right (hv.trans hq) h₂
  have hx' := lower_from_product h₁ (show 1-d ≤ 1-δ by linarith only [hb.d_low]) hx hp
  have hy' := lower_from_product h₂ (show 1-f ≤ 1-s by linarith only [hb.f_low]) hy hq
  have f₀ := (by norm_num : 0 ≤ s).trans hb.f_low
  exact ⟨by linarith only [hx',hb.f_low],hs.2.1,by linarith only [hy',hb.d_low],hs.2.2.2,
    by nlinarith only [hp,mul_nonneg hb.d_pos.le hx],by nlinarith only [hq,mul_nonneg f₀ hy],hp,hq⟩

theorem RowFrame.right_coords {r : Row} (S : RowFrame h c d f Y Z P Q R r) (hr : r.right = true) :
    (95657/115500 : ℝ) ≤ P.1 ∧ P.1 ≤ 1 ∧ (s/α) ≤ P.2 ∧ P.2 ≤ 19843/51000 ∧
      s ≤ P.1-c ∧ s ≤ d-P.2 := by
  have hb : SideBox h c d f := by simpa [hr] using S.sideBox
  have hP := S.frame.square 2
  have hp := S.frame.caps
  simp only [hr,ite_true] at hp
  have hneg := right_point_signed S.frame.clearance 2 hp.1
  have hy := (coord_clearance S.frame.anchors S.frame.square S.frame.clearance 2).2
  rw [sarea_swap₁₂ (c,0) (1,d)] at hneg
  exact right_coordinates hb hP hneg hy

theorem RowFrame.left_coords {r : Row} (S : RowFrame h c d f Y Z P Q R r) (hr : r.right = false) :
    (95657/115500 : ℝ) ≤ R.2 ∧ R.2 ≤ 1 ∧ (s/α) ≤ R.1 ∧ R.1 ≤ 19843/51000 ∧
      s ≤ R.2-h ∧ s ≤ f-R.1 := by
  have hb : SideBox c h f d := by simpa [hr] using S.sideBox
  have hR := S.frame.square 4
  have hp := S.frame.caps
  simp only [hr,Bool.false_eq_true,ite_false] at hp
  let W : Fin 5 → Point := transpose ∘ ![Y,Z,P,Q,R]
  have hm : 93/2000 ≤ minTriangleArea (config c h f d W) := by
    dsimp only [W]
    rw [minTriangleArea_transpose]
    exact S.frame.clearance
  have hneg := right_point_signed hm 4 (inCell_transpose (k := .left) hp.2.2)
  have hy := (coord_clearance S.frame.anchors S.frame.square S.frame.clearance 4).1
  rw [sarea_swap₁₂ (h,0) (1,f)] at hneg
  exact right_coordinates hb (unitSquare_transpose hR) hneg hy

private theorem top_bounds_right {r : Row} (S : RowFrame h c d f Y Z P Q R r) (hr : r.right = true) :
    (s+s/(1-δ) ≤ (V r.inner).1 ∧ (V r.inner).1 ≤ 1 ∧ δ+s/(1-s) ≤ (V r.inner).2 ∧ (V r.inner).2 ≤ 1) ∧
    (s+(3*s)/(1-δ) ≤ (V r.outer).1 ∧ (V r.outer).1 ≤ 1 ∧
      δ+(3*s)/(1-s) ≤ (V r.outer).2 ∧ (V r.outer).2 ≤ 1) := by
  have hb : SideBox h c d f := by simpa [hr] using S.sideBox
  have hi := S.frame.square_physical ⟨r.inner,by cases r <;> decide⟩
  have ho := S.frame.square_physical ⟨r.outer,by cases r <;> decide⟩
  obtain ⟨a,b,c,d,-⟩ := top_coordinates hb hi (by norm_num) S.nested.inner_low
  obtain ⟨u₀,u₁,v₀,v₁,-⟩ := top_coordinates hb ho (by norm_num) S.nested.outer_low
  exact ⟨⟨a,b,c,d⟩,⟨u₀,u₁,v₀,v₁⟩⟩

private theorem top_bounds_left {r : Row} (S : RowFrame h c d f Y Z P Q R r) (hr : r.right = false) :
    (δ+s/(1-s) ≤ (V r.inner).1 ∧ (V r.inner).1 ≤ 1 ∧ s+s/(1-δ) ≤ (V r.inner).2 ∧ (V r.inner).2 ≤ 1) ∧
    (δ+(3*s)/(1-s) ≤ (V r.outer).1 ∧ (V r.outer).1 ≤ 1 ∧
      s+(3*s)/(1-δ) ≤ (V r.outer).2 ∧ (V r.outer).2 ≤ 1) := by
  have hb : SideBox c h f d := by simpa [hr] using S.sideBox
  have hi := unitSquare_transpose (S.frame.square_physical ⟨r.inner,by cases r <;> decide⟩)
  have ho := unitSquare_transpose (S.frame.square_physical ⟨r.outer,by cases r <;> decide⟩)
  obtain ⟨a,b,c,d,-⟩ := top_coordinates hb hi (by norm_num) S.nested.transpose.inner_low
  obtain ⟨u₀,u₁,v₀,v₁,-⟩ := top_coordinates hb ho (by norm_num) S.nested.transpose.outer_low
  exact ⟨⟨c,d,a,b⟩,⟨v₀,v₁,u₀,u₁⟩⟩

set_option maxHeartbeats 2000000 in
theorem RowFrame.box {r : Row} (S : RowFrame h c d f Y Z P Q R r) : Box (bounds r) g := by
  have hh := S.frame.anchors.2.2.1
  have hc := S.frame.anchors.2.2.2.2.2
  cases r
  case RTTm | RTTp =>
    have hb : SideBox h c d f := S.sideBox
    obtain ⟨hu,hu',hv,hv',hz,hz',hw,hw'⟩ := lower_coordinates S.frame hh.le hb.c_high
    obtain ⟨hp,hp',hq,hq',-,-⟩ := S.right_coords rfl
    obtain ⟨⟨ia,ib,ic,id⟩,⟨oa,ob,oc,od⟩⟩ := top_bounds_right S rfl
    intro i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      norm_num [bounds,boundList,coordinates,Row.inner,Row.outer,physicalPoint] at ia ib ic id oa ob oc od ⊢ <;>
      exact ⟨by linarith only [hb.h_low,hb.c_low,hb.d_low,hb.f_low,hu,hv,hz,hw,hp,hq,ia,ic,oa,oc],
        by linarith only [hh,hb.c_high,hb.d_high,hb.f_high,hu',hv',hz',hw',hp',hq',ib,id,ob,od]⟩
  case TTLm | TTLp =>
    have hb : SideBox c h f d := S.sideBox
    obtain ⟨hu,hu',hv,hv',hz,hz',hw,hw'⟩ := lower_coordinates S.frame hb.c_high hc.le
    obtain ⟨hp,hp',hq,hq',-,-⟩ := S.left_coords rfl
    obtain ⟨⟨ia,ib,ic,id⟩,⟨oa,ob,oc,od⟩⟩ := top_bounds_left S rfl
    intro i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      norm_num [bounds,boundList,coordinates,Row.inner,Row.outer,physicalPoint] at ia ib ic id oa ob oc od ⊢ <;>
      exact ⟨by linarith only [hb.h_low,hb.c_low,hb.d_low,hb.f_low,hu,hv,hz,hw,hp,hq,ia,ic,oa,oc],
        by linarith only [hc,hb.c_high,hb.d_high,hb.f_high,hu',hv',hz',hw',hp',hq',ib,id,ob,od]⟩

end

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
