module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.FactorCaps

/-! An affine upper envelope for the product in a support inequality. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace Cert Expr IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt Relation areaIndex SupportStep
  signed_areaVars_index valid)
open CentralPairThreeCaps (RecordsHold record_sound signedExpr signedExpr_eval absoluteKnown)

structure SupportEnvelope where
  proof : SupportProof
  X : Bracket
  Y : Bracket
  Z : Bracket
  sx : Bool
  sy : Bool
  sz : Bool
  rate : ℚ
  first : ℕ
  second : ℕ

def SupportEnvelope.step (s : SupportEnvelope) : SupportStep :=
  ⟨areaIndex s.X,areaIndex s.Y,areaIndex s.Z,s.rate⟩

def SupportEnvelope.check (s : SupportEnvelope) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  let a := recordAt rs s.first
  let b := recordAt rs s.second
  absoluteKnown tb s.X s.sx && absoluteKnown tb s.Y s.sy && absoluteKnown tb s.Z s.sz &&
    s.proof.check tb && decide (s.proof.step.x = s.step.x ∧ s.proof.step.y = s.step.y ∧
      s.proof.step.z = s.step.z ∧ s.proof.step.rate = s.step.rate) &&
    a.index == areaIndex s.X && b.index == areaIndex s.Y && a.lower != b.lower

def SupportEnvelope.expr (s : SupportEnvelope) (rs : Array Endpoint) : Expr :=
  let a := (recordAt rs s.first).value
  let b := (recordAt rs s.second).value
  k a*signedExpr s.Y s.sy+k (b-s.rate)*signedExpr s.X s.sx+k s.rate*signedExpr s.Z s.sz-k (a*b)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "A" => areaVars V

theorem Core.support_envelope (S : Core h c d f Y Z P Q R) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {rs : Array Endpoint} (hr : RecordsHold A rs) {s : SupportEnvelope} (hc : s.check tb rs = true) :
    0 ≤ (s.expr rs).eval z := by
  simp only [SupportEnvelope.check,Bool.and_eq_true,absoluteKnown,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hrel⟩,heq⟩,ha⟩,hb⟩,hop⟩ := hc
  have h := S.support_proof ht hrel
  rw [show s.proof.step.polynomial = s.step.polynomial from by
    simp only [SupportStep.polynomial,heq.1,heq.2.1,heq.2.2.1,heq.2.2.2]] at h
  have hA := record_sound (S.domain.area_vars 0).1 hr s.first
  have hB := record_sound (S.domain.area_vars 0).1 hr s.second
  simp only [Endpoint.Holds,ha,hb] at hA hB
  simp only [SupportEnvelope.expr,eval_plus,eval_minus,eval_times,eval_k,signedExpr_eval,
    signed_areaVars_index _ _ ht hx.1 hx.2,signed_areaVars_index _ _ ht hy.1 hy.2,
    signed_areaVars_index _ _ ht hz.1 hz.2,Rat.cast_sub,Rat.cast_mul]
  norm_num [SupportEnvelope.step,SupportStep.polynomial,IntervalCertificate.Polynomial.eval] at h
  rcases h₁ : (recordAt rs s.first).lower <;> rcases h₂ : (recordAt rs s.second).lower
  · simp [h₁,h₂] at hop
  · simp [h₁,h₂] at hA hB
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · simp [h₁,h₂] at hA hB
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · simp [h₁,h₂] at hop

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
