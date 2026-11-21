module

public import Heilbronn.Ten.OneCorner.ThreeLowerSide.Bounds
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.LocalFactors

/-! The side-cap factors in the common rational coordinate box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSide

open Pentagon ThreeLowerTwoTop Cover SignTrace Cert Expr
open Nine.SixBoundary (transpose)

inductive SideSlack
  | right_x | right_y | right_d | right_support | right_cmax | right_hmin | right_dmin | right_ymax
  | left_x | left_y | left_f | left_support | left_hmax | left_cmin | left_fmin | left_xmax

def SideSlack.location : SideSlack → Location
  | .right_x | .right_y | .right_d | .right_support | .right_cmax | .right_hmin | .right_dmin | .right_ymax =>
    .right
  | _ => .left

def SideSlack.expr (slack : SideSlack) (r : ℕ) : Expr :=
  let h := coordinateExpr 0
  let c := coordinateExpr 1
  let d := coordinateExpr 2
  let f := coordinateExpr 3
  let (x,y) := pointExpr r
  match slack with
  | .right_x => x-c-k σ
  | .right_y => d-y-k σ
  | .right_d => d-k (4*σ)
  | .right_support => d*c*(k 1-c)-k σ
  | .right_cmax => k (177/200)-c
  | .right_hmin => h-k (929/1000)
  | .right_dmin => d-k (319/500)
  | .right_ymax => k (191/500)-y
  | .left_x => f-x-k σ
  | .left_y => y-h-k σ
  | .left_f => f-k (4*σ)
  | .left_support => f*h*(k 1-h)-k σ
  | .left_hmax => k (177/200)-h
  | .left_cmin => c-k (929/1000)
  | .left_fmin => f-k (319/500)
  | .left_xmax => k (191/500)-x

inductive SideFactor
  | base (f : TopFactor)
  | side (slack : SideSlack) (r : Fin 2)

def SideFactor.expr : SideFactor → Expr
  | .base f => f.expr
  | .side slack r => slack.expr (8+r.val)

def SideFactor.ok (p q : Location) (tb : List SFact) : SideFactor → Bool
  | .base f => ThreeLowerTwoTop.factorOK tb f
  | .side slack r => (if r = 0 then p else q) == slack.location

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z
local notation "U" => unitCoordinates z
local notation "W" => config h c d f ![X,Y,Z,P,Q]
local notation "s" => (93 / 1000 : ℝ)

theorem side_factor (S : LowerCore h c d f X Y Z P Q) (slack : SideSlack) (r : Fin 2)
    (hs : InCell h c d f (W (upperIndex r)) slack.location.cell) :
    0 ≤ (slack.expr (8+r.val)).eval U := by
  have right (hl : slack.location = .right) : RightBounds h c d (W (upperIndex r)) :=
    right_at S r (by rwa [hl] at hs)
  have left (hl : slack.location = .left) : RightBounds c h f (transpose (W (upperIndex r))) :=
    left_at S r (by rwa [hl] at hs)
  have eq : V (8+r.val) = W (upperIndex r) := by fin_cases r <;> rfl
  cases slack <;> first
    | have hb := right rfl
      rw [← eq] at hb
      clear right left hs eq
      obtain ⟨hx,hy,hd,hc,hcm,hhm,hdm,hym⟩ := hb
      fin_cases r <;> simp [physicalPoint,coordinates,transpose] at hx hy hym <;>
        simp [SideSlack.expr,pointExpr,coordinates,σ] <;>
        first | linarith only [hx] | linarith only [hy] | linarith only [hd] |
          linarith only [hc] | linarith only [hcm] | linarith only [hhm] |
          linarith only [hdm] | linarith only [hym]
    | have hb := left rfl
      rw [← eq] at hb
      clear right left hs eq
      obtain ⟨hx,hy,hd,hc,hcm,hhm,hdm,hym⟩ := hb
      fin_cases r <;> simp [physicalPoint,coordinates,transpose] at hx hy hym <;>
        simp [SideSlack.expr,pointExpr,coordinates,σ] <;>
        first | linarith only [hx] | linarith only [hy] | linarith only [hd] |
          linarith only [hc] | linarith only [hcm] | linarith only [hhm] |
          linarith only [hdm] | linarith only [hym]

theorem Frame.factor_nonnegative {p q : Location} (S : Frame h c d f X Y Z P Q p q)
    (huv : Y.2 ≤ Y.1) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {factor : SideFactor} (hf : factor.ok p q tb = true) : 0 ≤ factor.expr.eval U := by
  cases factor with
  | base f => exact ThreeLowerTwoTop.LowerCore.local_factor S.lower huv ht hf
  | side slack r =>
    have he : (if r = 0 then p else q) = slack.location := beq_iff_eq.mp hf
    have hpos : InCell h c d f (W (upperIndex r)) slack.location.cell := by
      rw [← he]
      fin_cases r
      · exact S.locP
      · exact S.locQ
    exact side_factor S.lower slack r hpos

end

end Heilbronn.Ten.OneCorner.ThreeLowerSide
