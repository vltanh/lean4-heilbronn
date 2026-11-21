module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Box
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.MeshFactors
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Spread

/-! The box, placement, and local geometric premises of a cubic factor. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open TwoLowerSideTop (Box Endpoints coordinates physicalPoint unitCoordinates coord_eval eval_x eval_y
  eval_bracket withSign)
open Pentagon (triangleCost quadCost areaTriangleOK areaQuadOK labelsOK_sound spreadOK σ)
open Nine.QuadrilateralHull (quadArea)
open Cover SignTrace Cert Expr

def commonOK (m : Model) (tb : List SFact) : TwoLowerSideTop.Factor → Bool
  | .affine i => decide (i ≤ 36)
  | .lower | .fan | .leftSupport => true
  | .triangle t sg ps => areaTriangleOK tb t sg ps
  | .quad q ps => areaQuadOK tb q true ps
  | .side left _ i => if left then i == m.leftLabel else i == m.rightLabel
  | _ => false

def factorOK (m : Model) (tb : List SFact) : Factor → Bool
  | .common f => commonOK m tb f
  | .affineSum _ | .center | .rightSupport => true
  | .upperQuad i => areaQuadOK tb (0,2,i,1) true [5,6]
  | .drop vertical i ps => areaTriangleOK tb (0,if vertical then 2 else 1,i) vertical ps
  | .mesh l sg j => meshOK tb l sg && decide (j ≤ 4)
  | .spread q u v i j _ => spreadOK tb q true u v i j (1457/250)

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "s" => (93/1000 : ℝ)

set_option maxHeartbeats 1100000 in
private theorem common_factor (S : Core h c d f Y Z P Q R m) {bound : Endpoints}
    (hb : Box bound z) (hw : ∀ i, (bound i).1 < (bound i).2)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {f : TwoLowerSideTop.Factor} (hf : commonOK m tb f = true) :
    0 ≤ (f.expr bound).eval (unitCoordinates bound z) := by
  cases f with
  | affine i => exact S.toLowerFrame.affine_nonnegative hb hw i
  | lower =>
    norm_num [TwoLowerSideTop.Factor.expr,coord_eval _ _ hw,coordinates]
    linarith only [S.toLowerFrame.lower_product]
  | fan =>
    norm_num [TwoLowerSideTop.Factor.expr,coord_eval _ _ hw,coordinates,σ]
    linarith only [S.toLowerFrame.lower_slacks.fan]
  | leftSupport =>
    norm_num [TwoLowerSideTop.Factor.expr,coord_eval _ _ hw,coordinates,σ]
    linarith only [S.left_support]
  | triangle t sg ps =>
    have hc := S.triangle_checked ht hf
    cases sg <;>
      simp [TwoLowerSideTop.Factor.expr,withSign,sgArea,eval_bracket _ _ hw] at hc ⊢ <;> linarith only [hc]
  | quad q ps =>
    have hc := S.quad_checked ht hf
    rcases q with ⟨a,b,c,d⟩
    simp [TwoLowerSideTop.Factor.expr,quadArea,eval_bracket _ _ hw,Bracket.eval] at hc ⊢
    linarith only [hc]
  | side left vertical i =>
    cases left
    · have he : i = m.rightLabel := beq_iff_eq.mp hf
      subst i
      have ⟨_,_,_,_,hx,hy⟩ := S.right_box
      cases vertical <;> cases m <;>
        norm_num [Model.rightIndex] at hx hy <;>
        simp [TwoLowerSideTop.Factor.expr,coord_eval _ _ hw,eval_x _ _ hw,eval_y _ _ hw,
          Model.rightLabel,Model.rightIndex,physicalPoint,coordinates,σ] <;>
        linarith only [hx,hy]
    · have he : i = m.leftLabel := beq_iff_eq.mp hf
      subst i
      have ⟨_,_,_,_,hx,hy⟩ := S.left_box
      cases vertical <;> cases m <;>
        norm_num [Model.leftIndex,Nine.SixBoundary.transpose] at hx hy <;>
        simp [TwoLowerSideTop.Factor.expr,coord_eval _ _ hw,eval_x _ _ hw,eval_y _ _ hw,
          Model.leftLabel,Model.leftIndex,physicalPoint,coordinates,σ] <;>
        linarith only [hx,hy]
  | topCount | drop _ _ _ | top _ _ _ _ | barycentric _ _ _ _ => cases hf

set_option maxHeartbeats 1200000 in
theorem Core.factor_nonnegative (S : Core h c d f Y Z P Q R m) {bound : Endpoints}
    (hb : Box bound z) (hw : ∀ i, (bound i).1 < (bound i).2)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {f : Factor} (hf : factorOK m tb f = true) :
    0 ≤ (f.expr m bound).eval (unitCoordinates bound z) := by
  cases f with
  | common f => exact common_factor S hb hw ht hf
  | affineSum i =>
    have hg := S.lower_sum
    have hc := S.central_box.sum_low
    fin_cases i
    · change 0 ≤ ((TwoLowerSideTop.point bound m.centralLabel).1+
        (TwoLowerSideTop.point bound m.centralLabel).2-k (787/880)).eval (unitCoordinates bound z)
      cases m <;>
        norm_num [Model.centralIndex] at hc <;>
        simp [eval_x _ _ hw,eval_y _ _ hw,Model.centralLabel,Model.centralIndex,
          physicalPoint,coordinates] <;> linarith only [hc]
    · norm_num [Factor.expr,coord_eval _ _ hw,coordinates]
      linarith only [hg.1]
    · norm_num [Factor.expr,coord_eval _ _ hw,coordinates]
      linarith only [hg.2]
  | center =>
    norm_num [Factor.expr,coord_eval _ _ hw,coordinates]
    linarith only [S.order]
  | rightSupport =>
    norm_num [Factor.expr,coord_eval _ _ hw,coordinates,σ]
    linarith only [S.right_support]
  | upperQuad i =>
    have hcheck : areaQuadOK tb (0,2,i,1) true [5,6] = true := hf
    have hc := S.quad_checked ht hcheck
    have e₀ : V 0 = (0,0) := rfl
    have e₁ : V 1 = (0,h) := rfl
    have e₂ : V 2 = (c,0) := rfl
    norm_num [quadCost,quadArea,σ,e₀,e₁,e₂,sarea] at hc
    norm_num [Factor.expr,coord_eval _ _ hw,eval_x _ _ hw,eval_y _ _ hw,coordinates,σ]
    nlinarith only [hc]
  | drop vertical i ps =>
    cases vertical
    · have hcheck : areaTriangleOK tb (0,1,i) false ps = true := hf
      have hc := S.triangle_checked ht hcheck
      have hi := (labelsOK_sound (by
        simp only [areaTriangleOK,Bool.and_eq_true] at hcheck
        exact hcheck.1.1.1)).1 i (by simp)
      have hs := S.toLowerFrame.square_physical ⟨i,hi⟩
      have e₀ : V 0 = (0,0) := rfl
      have e₁ : V 1 = (0,h) := rfl
      norm_num [sgArea,Bracket.eval,e₀,e₁,sarea] at hc
      simp only [Factor.expr,Bool.false_eq_true,ite_false,eval_minus,eval_k,eval_x _ _ hw]
      nlinarith only [hc,mul_nonneg (sub_nonneg.mpr S.anchors.2.2.1.le) hs.1]
    · have hcheck : areaTriangleOK tb (0,2,i) true ps = true := hf
      have hc := S.triangle_checked ht hcheck
      have hi := (labelsOK_sound (by
        simp only [areaTriangleOK,Bool.and_eq_true] at hcheck
        exact hcheck.1.1.1)).1 i (by simp)
      have hs := S.toLowerFrame.square_physical ⟨i,hi⟩
      have e₀ : V 0 = (0,0) := rfl
      have e₂ : V 2 = (c,0) := rfl
      norm_num [sgArea,Bracket.eval,e₀,e₂,sarea] at hc
      simp only [Factor.expr,ite_true,eval_minus,eval_k,eval_y _ _ hw]
      nlinarith only [hc,mul_nonneg (sub_nonneg.mpr S.anchors.2.2.2.2.2.le) hs.2.2.1]
  | mesh l sg j =>
    simp only [factorOK,Bool.and_eq_true,decide_eq_true_eq] at hf
    exact S.mesh_factor ht hw hf.1 hf.2
  | spread q u v i j sg => exact S.spread_factor ht hw hf

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
