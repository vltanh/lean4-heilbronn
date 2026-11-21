module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Box
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.SharedFactors
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.InitialSigns
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.LocalFactors

/-! Soundness of the printed factor witnesses for the four cubic sums. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Cover SignTrace Cert Expr
open Pentagon (σ triangleCost quadCost atLabels areaTriangleOK areaQuadOK triangleInside
  labelsOK_sound hasSign_sound triangleInside_sound quadConvex_sound quadInside_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open TopPair (top_position)

local notation "s" => (93/1000 : ℝ)

def factorOK (r : Row) (tb : List SFact) : Factor → Bool
  | .affine _ | .lower | .fan | .topCount => true
  | .leftSupport => !r.right
  | .triangle t sg ps => decide (ps.length ≤ 1) && areaTriangleOK tb t sg ps
  | .quad q ps => decide (ps.length ≤ 2) && areaQuadOK tb q true ps
  | .drop vertical l i =>
    areaTriangleOK tb (0,if vertical then 2 else 1,l) vertical [i]
  | .side left _ l => if left then !r.right && l == 9 else r.right && l == 7
  | .top _ _ l ps => decide (ps.length ≤ 1) && areaTriangleOK tb (3,4,l) false ps
  | .barycentric _ _ i t => i == r.inner && t == r.outer

@[simp] theorem x_eval (r : Row) (z : ℕ → ℝ) (i : ℕ) :
    (point (bounds r) i).1.eval (unitCoordinates (bounds r) z) = (physicalPoint z i).1 :=
  eval_x _ _ (width r) i

@[simp] theorem y_eval (r : Row) (z : ℕ → ℝ) (i : ℕ) :
    (point (bounds r) i).2.eval (unitCoordinates (bounds r) z) = (physicalPoint z i).2 :=
  eval_y _ _ (width r) i

@[simp] theorem bracket_eval (r : Row) (z : ℕ → ℝ) (t : Bracket) :
    (bracket (bounds r) t).eval (unitCoordinates (bounds r) z) = t.eval (physicalPoint z) :=
  eval_bracket _ _ (width r) t

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "U" => unitCoordinates
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Frame.triangle_cost {side : Bool} (S : Frame h c d f Y Z P Q R side) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {t : Bracket} {sg : Bool} {ps : List ℕ}
    (hk : ps.length ≤ 1) (hf : areaTriangleOK tb t sg ps = true) :
    (triangleCost ps.length : ℝ) ≤ sgArea sg (t.eval V) := by
  rcases t with ⟨a,b,c⟩
  simp only [areaTriangleOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hL,_⟩,hsg⟩,hIn⟩ := hf
  obtain ⟨hlt,hnd⟩ := labelsOK_sound hL
  have hm := S.selection (a::b::c::ps) (by simp) hlt hnd
  have hsg := hasSign_sound ht hsg
  rw [sgArea_eq_abs hsg]
  rcases ps with _ | ⟨p,_ | ⟨q,ls⟩⟩
  · have he : atLabels V [a,b,c] = ![V a,V b,V c] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost,σ,Bracket.eval] using ThresholdCosts.triangle_zero hm
  · have he : atLabels V [a,b,c,p] = ![V a,V b,V c,V p] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost,σ,Bracket.eval] using ThresholdCosts.triangle_one
      (triangleInside_sound ht (hIn p (by simp))) hm
  · simp at hk

theorem Frame.quad_cost {side : Bool} (S : Frame h c d f Y Z P Q R side) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : Pentagon.QuadLabels} {ps : List ℕ}
    (hk : ps.length ≤ 2) (hf : areaQuadOK tb q true ps = true) :
    (quadCost ps.length : ℝ) ≤ 2*quadArea (V q.1) (V q.2.1) (V q.2.2.1) (V q.2.2.2) := by
  rcases q with ⟨a,b,c,d⟩
  simp only [areaQuadOK,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hL,hsize⟩,hcv⟩,hIn⟩ := hf
  obtain ⟨hlt,hnd⟩ := labelsOK_sound hL
  have hm := S.selection (a::b::c::d::ps) (by simp) hlt hnd
  rcases ps with _ | ⟨p,_ | ⟨q,_ | ⟨r,ls⟩⟩⟩
  · simp at hsize
  · have he : atLabels V [a,b,c,d,p] = ![V a,V b,V c,V d,V p] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [quadCost] using ThresholdCosts.quad_one (quadInside_sound ht (hIn p (by simp))) hm
  · have he : atLabels V [a,b,c,d,p,q] = ![V a,V b,V c,V d,V p,V q] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [quadCost,σ] using ThresholdCosts.quad_two (quadConvex_sound ht hcv)
      (quadInside_sound ht (hIn p (by simp))) (quadInside_sound ht (hIn q (by simp))) hm
  · simp at hk


theorem RowFrame.barycentric {r : Row} (S : RowFrame h c d f Y Z P Q R r) :
    (0 ≤ 4*(V r.inner).1-1-2*f-(V r.outer).1) ∧
    (0 ≤ 4*(V r.inner).2-1-2*d-(V r.outer).2) ∧
    (0 ≤ 2+f+(V r.outer).1-4*(V r.inner).1) ∧
    (0 ≤ 2+d+(V r.outer).2-4*(V r.inner).2) := by
  let I := V r.inner
  let T := V r.outer
  let A := sarea D T F
  let a := sarea D T I
  let b := sarea T F I
  let c' := sarea F D I
  have hm := S.frame.selection [3,r.outer,4,r.inner] (by simp)
    (by cases r <;> decide) (by cases r <;> decide)
  have he : atLabels V [3,r.outer,4,r.inner] = ![D,T,F,I] := by funext i; fin_cases i <;> rfl
  rw [he] at hm
  have hi := S.nested.inside
  have ha : s ≤ a := signed_clearance (P := ![D,T,F,I]) hm 0 1 3 (by decide) (by decide) (by decide) hi.1
  have hb : s ≤ b := signed_clearance (P := ![D,T,F,I]) hm 1 2 3 (by decide) (by decide) (by decide) hi.2.1
  have hc : s ≤ c' := signed_clearance (P := ![D,T,F,I]) hm 2 0 3 (by decide) (by decide) (by decide) hi.2.2
  have hA : 0 < A := inTri_pos hi
  have hU : A < 4*s := S.nested.outer_high
  have ga : 0 ≤ 4*a-A := by linarith only [ha,hU]
  have gb : 0 ≤ 4*b-A := by linarith only [hb,hU]
  have gc : 0 ≤ 4*c'-A := by linarith only [hc,hU]
  have eu : A*I.1 = a*f+b+c'*T.1 := by simp only [A,a,b,c',sarea]; ring
  have ev : A*I.2 = a+b*d+c'*T.2 := by simp only [A,a,b,c',sarea]; ring
  have es : A = a+b+c' := (sarea_add_sarea_add_sarea D T F I).symm
  have hT : T ∈ unitSquare := S.frame.square_physical ⟨r.outer,by cases r <;> decide⟩
  have htf : InCell h c d f T .top := by
    change sarea D F T < 0
    rw [sarea_swap₂₃ D T,neg_lt_zero]
    exact hA
  have ⟨tx,ty⟩ := top_position S.frame.anchors hT htf
  have df : 0 ≤ 1-f := sub_nonneg.mpr (S.frame.anchors.2.2.2.2.1.trans S.frame.anchors.2.2.2.2.2.le)
  have dd : 0 ≤ 1-d := sub_nonneg.mpr (S.frame.anchors.2.1.trans S.frame.anchors.2.2.1.le)
  refine ⟨nonneg_of_mul_nonneg_right ?_ hA,nonneg_of_mul_nonneg_right ?_ hA,
    nonneg_of_mul_nonneg_right ?_ hA,nonneg_of_mul_nonneg_right ?_ hA⟩
  · nlinarith only [eu,congrArg (fun x => f*x) es,mul_nonneg gb df,mul_nonneg gc (sub_nonneg.mpr tx.le)]
  · nlinarith only [ev,congrArg (fun x => d*x) es,mul_nonneg ga dd,mul_nonneg gc (sub_nonneg.mpr ty.le)]
  · nlinarith only [eu,es,mul_nonneg ga df,mul_nonneg gc (sub_nonneg.mpr hT.2.1)]
  · nlinarith only [ev,es,mul_nonneg gb dd,mul_nonneg gc (sub_nonneg.mpr hT.2.2.2)]

set_option maxHeartbeats 1000000 in
theorem RowFrame.factor_nonnegative {r : Row} (S : RowFrame h c d f Y Z P Q R r) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {factor : Factor} (hf : factorOK r tb factor = true) :
    0 ≤ (factor.expr (bounds r)).eval (U (bounds r) z) := by
  cases factor with
  | affine i => exact S.frame.toLowerFrame.affine_nonnegative S.box (width r) i
  | lower =>
    simp only [Factor.expr,eval_minus,eval_times,eval_k,coord_eval _ _ (width r),coordinates]
    norm_num
    linarith only [S.frame.lower_product]
  | fan =>
    simp only [Factor.expr,eval_minus,eval_times,eval_k,coord_eval _ _ (width r),coordinates,σ]
    norm_num
    linarith only [S.frame.lower_slacks.fan]
  | topCount =>
    simp only [Factor.expr,eval_minus,eval_times,eval_k,coord_eval _ _ (width r),coordinates,σ]
    norm_num
    linarith only [S.capCost]
  | leftSupport =>
    have hr : r.right = false := by simpa [factorOK] using hf
    have hc := S.frame.caps
    simp only [hr,Bool.false_eq_true,ite_false] at hc
    have hs := (left_cap_support S.frame.anchors S.frame.square S.frame.clearance 4 hc.2.2).2.1
    simp only [Factor.expr,eval_minus,eval_times,eval_k,coord_eval _ _ (width r),coordinates,σ]
    norm_num
    linarith only [hs]
  | triangle t sg ps =>
    simp only [factorOK,Bool.and_eq_true,decide_eq_true_eq] at hf
    have hc := S.frame.triangle_cost ht hf.1 hf.2
    cases sg <;> simp [Factor.expr,withSign,sgArea] at hc ⊢ <;> linarith only [hc]
  | quad q ps =>
    simp only [factorOK,Bool.and_eq_true,decide_eq_true_eq] at hf
    have hc := S.frame.quad_cost ht hf.1 hf.2
    rcases q with ⟨a,b,c,d⟩
    simp [Factor.expr,quadArea,Bracket.eval] at hc ⊢
    linarith only [hc]
  | drop vertical l i =>
    cases vertical
    · have hf : areaTriangleOK tb (0,1,l) false [i] = true := hf
      have hc := S.frame.triangle_cost ht (by simp : [i].length ≤ 1) hf
      have hl := (labelsOK_sound (by
        have hv := hf
        simp only [areaTriangleOK,Bool.and_eq_true] at hv
        exact hv.1.1.1)).1
        l (by simp)
      have hS := S.frame.square_physical ⟨l,hl⟩
      have he : (3*s : ℝ) ≤ h*(V l).1 := by
        have e₀ : V 0 = (0,0) := rfl
        have e₁ : V 1 = (0,h) := rfl
        simp only [Bracket.eval,e₀,e₁] at hc
        norm_num [triangleCost,σ,sgArea,sarea] at hc
        linarith only [hc]
      simp only [Factor.expr,Bool.false_eq_true,ite_false,eval_minus,eval_k,x_eval,σ]
      norm_num
      nlinarith only [he,mul_nonneg (sub_nonneg.mpr S.frame.anchors.2.2.1.le) hS.1]
    · have hf : areaTriangleOK tb (0,2,l) true [i] = true := hf
      have hc := S.frame.triangle_cost ht (by simp : [i].length ≤ 1) hf
      have hl := (labelsOK_sound (by
        have hv := hf
        simp only [areaTriangleOK,Bool.and_eq_true] at hv
        exact hv.1.1.1)).1
        l (by simp)
      have hS := S.frame.square_physical ⟨l,hl⟩
      have he : (3*s : ℝ) ≤ c*(V l).2 := by
        have e₀ : V 0 = (0,0) := rfl
        have e₂ : V 2 = (c,0) := rfl
        simp only [Bracket.eval,e₀,e₂] at hc
        norm_num [triangleCost,σ,sgArea,sarea] at hc
        linarith only [hc]
      simp only [Factor.expr,ite_true,eval_minus,eval_k,y_eval,σ]
      norm_num
      nlinarith only [he,mul_nonneg (sub_nonneg.mpr S.frame.anchors.2.2.2.2.2.le) hS.2.2.1]
  | side left vertical l =>
    cases left
    · simp only [factorOK,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq] at hf
      obtain ⟨hr,rfl⟩ := hf
      have hc := S.right_coords hr
      cases vertical <;>
        simp [Factor.expr,width,physicalPoint,coordinates,σ] <;>
        linarith only [hc.2.2.2.2.1,hc.2.2.2.2.2]
    · simp only [factorOK,ite_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hf
      obtain ⟨hr,rfl⟩ := hf
      have hc := S.left_coords hr
      cases vertical <;>
        simp [Factor.expr,width,physicalPoint,coordinates,σ] <;>
        linarith only [hc.2.2.2.2.1,hc.2.2.2.2.2]
  | top vertical projected l ps =>
    simp only [factorOK,Bool.and_eq_true,decide_eq_true_eq] at hf
    have hc := S.frame.triangle_cost ht hf.1 hf.2
    change (triangleCost ps.length : ℝ) ≤ -sarea D F (V l) at hc
    have hl := (labelsOK_sound (by
      have hv := hf.2
      simp only [areaTriangleOK,Bool.and_eq_true,decide_eq_true_eq] at hv
      exact hv.1.1.1)).1 l (by simp)
    have hS := S.frame.square_physical ⟨l,hl⟩
    have h₀ : (0:ℝ) ≤ (triangleCost ps.length : ℝ) := by
      have h := hf.1
      rcases ps with _ | ⟨a,_ | ⟨b,ls⟩⟩
      · norm_num [triangleCost,σ]
      · norm_num [triangleCost,σ]
      · simp at h
    have he := ThreeLowerTwoTop.top_cost S.frame.anchors hS hc h₀
    cases vertical <;> cases projected <;>
      simp [Factor.expr,width,coordinates] <;> tauto
  | barycentric vertical upper i t =>
    simp only [factorOK,Bool.and_eq_true,beq_iff_eq] at hf
    obtain ⟨rfl,rfl⟩ := hf
    have hb := S.barycentric
    cases vertical <;> cases upper <;> simp [Factor.expr,width,coordinates] <;> linarith only [hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]

end

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
