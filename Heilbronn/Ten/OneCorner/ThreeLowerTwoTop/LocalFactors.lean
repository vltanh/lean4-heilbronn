module

public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Factors
public import Heilbronn.Ten.OneCorner.Pentagon.GlobalFactors
public import Heilbronn.Ten.OneCorner.Pentagon.MeshCosts
public import Heilbronn.Ten.OneCorner.Pentagon.SpecialCosts

/-! Geometric premises for the local factors of the ten polynomial leaves. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open Pentagon Cover SignTrace Cert Expr

def factorOK (tb : List SFact) : TopFactor → Bool
  | .common f =>
    match f with
    | .affine _ | .global _ => true
    | .triangle t sg ps => areaTriangleOK tb t sg ps
    | .quad q sg ps => areaQuadOK tb q sg ps
    | .drop i t ps => dropOK tb i t ps
    | .ear _ => false
    | .mesh l sg index => meshSlackOK tb l sg index
    | .spread q orient u v i j _ r => spreadOK tb q orient u v i j r
  | .top _ _ r ps => (r == 8 || r == 9) && areaTriangleOK tb (3,4,r) false ps

section
variable {h c d f : ℝ} {X Y Z P Q : Point}

local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z
local notation "U" => unitCoordinates z
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem top_cost {R : Point} {t : ℝ} (S : C1Anchors h c d f)
    (hR : R ∈ unitSquare) (ht : t ≤ -sarea D F R) (h₀ : 0 ≤ t) :
    t ≤ R.1-f ∧ t ≤ R.2-d ∧ t ≤ (1-d)*(R.1-f) ∧ t ≤ (1-f)*(R.2-d) := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S
  have hd₁ : 0 ≤ 1-d := sub_nonneg.mpr (hdh.trans hh.le)
  have hf₁ : 0 ≤ 1-f := sub_nonneg.mpr (hfc.trans hc.le)
  have hx : t ≤ (1-d)*(R.1-f) := by
    simp only [sarea] at ht
    nlinarith only [ht,mul_nonneg hf₁ (sub_nonneg.mpr hR.2.2.2)]
  have hy : t ≤ (1-f)*(R.2-d) := by
    simp only [sarea] at ht
    nlinarith only [ht,mul_nonneg hd₁ (sub_nonneg.mpr hR.2.1)]
  have hx₀ : 0 ≤ R.1-f := nonneg_of_mul_nonneg_right (h₀.trans hx)
    (sub_pos.mpr (hdh.trans_lt hh))
  have hy₀ : 0 ≤ R.2-d := nonneg_of_mul_nonneg_right (h₀.trans hy)
    (sub_pos.mpr (hfc.trans_lt hc))
  exact ⟨hx.trans (by nlinarith only [mul_nonneg hd.le hx₀]),
    hy.trans (by nlinarith only [mul_nonneg hf.le hy₀]),hx,hy⟩

theorem LowerCore.top_factor (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {i : ℕ} {vertical projected : Bool} {ps : List ℕ}
    (hR : i = 8 ∨ i = 9) (hf : areaTriangleOK tb (3,4,i) false ps = true) :
    0 ≤ (TopFactor.top vertical projected i ps).expr.eval U := by
  have hc := S.triangle_checked ht hf
  have hm : (triangleCost ps.length : ℝ) ≤ -sarea D F (V i) := by
    simp [Factor.expr,signedExpr,Bracket.eval] at hc
    exact hc
  have h₀ : (0 : ℝ) ≤ (triangleCost ps.length : ℝ) := by
    match ps.length with
    | 0 | 1 | 2 | _ + 3 => norm_num [triangleCost,σ]
  have hs := top_cost S.anchors (S.square_physical ⟨i,by omega⟩) hm h₀
  rcases hR with rfl | rfl <;> cases vertical <;> cases projected <;>
    simp [TopFactor.expr,pointExpr,physicalPoint,coordinates] at hs ⊢ <;>
    tauto

theorem LowerCore.local_factor (S : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {factor : TopFactor} (hf : factorOK tb factor = true) : 0 ≤ factor.expr.eval U := by
  cases factor with
  | common f =>
    cases f with
    | affine i => exact S.affine_nonnegative huv i
    | global g => exact S.global_nonnegative huv g
    | triangle t sg ps => exact S.triangle_checked ht hf
    | quad q sg ps => exact S.quad_checked ht hf
    | drop i t ps => exact S.drop_checked ht hf
    | ear e => cases hf
    | mesh l sg index => exact S.mesh_checked ht hf
    | spread q orient u v i j sg r => exact S.spread_checked ht hf
  | top vertical projected i ps =>
    simp only [factorOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hf
    exact LowerCore.top_factor S ht hf.1 hf.2

end

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
