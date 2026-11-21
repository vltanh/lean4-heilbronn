module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.ScalarStages
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.BoundFactors

/-! The actual contact and earlier-box affine ceilings for support factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace Cert Expr IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars areaIndex recordAt signed_areaVars_index)
open CentralPairThreeCaps (RecordsHold record_sound signedExpr signedExpr_eval endpointOK endpoint_cast
  absoluteKnown elementary cappedContact contactCapExpr UpperReference)
open Pentagon (areaQuadOK)

def contactAffine (b : Box) : Fin 4 → Expr
  | 0 => k (1-b.lower 1)*v 0+k (b.lower 1)*v 2
  | 1 => k (1-b.lower 0)*v 1+k (b.lower 0)*v 3
  | 2 => k 1-k (1-b.upper 3)*v 0-k (b.upper 3)*v 2
  | _ => k 1-k (1-b.upper 2)*v 1-k (b.upper 2)*v 3

inductive CapRef
  | original (cap : UpperReference)
  | affine (i : Fin 4)

def CapRef.check (ref : CapRef) (tb : List SFact) (rs : Array Endpoint)
    (t : Bracket) (sg : Bool) : Bool :=
  match ref with
  | .original a => a.check tb rs t sg
  | .affine i => absoluteKnown tb t sg && areaIndex t == areaIndex (cappedContact i)

def CapRef.expr (ref : CapRef) (b : Box) (rs : Array Endpoint) : Expr :=
  match ref with
  | .original a => a.expr rs
  | .affine i => contactAffine b i

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "A" => areaVars V

theorem Core.elementary_nonneg (S : Core h c d f Y Z P Q R) (i : Fin 7) (hi : i ≠ 5) :
    0 ≤ (elementary i).eval z := by
  fin_cases i <;> norm_num [elementary,coordinates]
  · exact S.anchors.2.1
  · exact S.anchors.2.2.2.2.1
  · exact S.order
  · linarith only [S.right_witness.side]
  · linarith only [S.left_witness.side]
  · exact (hi rfl).elim
  · have ht := S.initial_signs
    have hc : areaQuadOK initial (1,2,3,4) true [6,7] = true := by decide +kernel
    have h := S.domain.quad_checked ht hc
    norm_num [Pentagon.quadCost,Pentagon.σ,Nine.QuadrilateralHull.quadArea,physicalPoint,coordinates,sarea] at h
    linarith only [h]

theorem Core.contact_cap (S : Core h c d f Y Z P Q R) (i : Fin 4) :
    A (areaIndex (cappedContact i)) ≤ (contactCapExpr i).eval z := by
  have ht := S.initial_signs
  have h (i : Fin 4) : sgArea true ((cappedContact i).eval V) = A (areaIndex (cappedContact i)) := by
    apply signed_areaVars_index _ _ ht <;> fin_cases i <;> decide +kernel
  rw [← h]
  fin_cases i <;> norm_num [contactCapExpr,cappedContact,coordinates,physicalPoint,sgArea,Bracket.eval,sarea]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.1)
      (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.2.2.2.1) (S.anchors.1.trans_le S.anchors.2.1).le]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.1)
      (sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.2.2.2.1)
      (sub_nonneg.mpr (S.anchors.2.1.trans S.anchors.2.2.1.le))]


theorem Core.contact_affine (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z) (i : Fin 4) :
    A (areaIndex (cappedContact i)) ≤ (contactAffine b i).eval z := by
  have ht := S.initial_signs
  have hs (i : Fin 4) : sgArea true ((cappedContact i).eval V) = A (areaIndex (cappedContact i)) := by
    apply signed_areaVars_index _ _ ht <;> fin_cases i <;> decide +kernel
  rw [← hs]
  have hc : (b.lower 1 : ℝ) ≤ c := (hb 1).1
  have hh : (b.lower 0 : ℝ) ≤ h := (hb 0).1
  have hd : d ≤ (b.upper 2 : ℝ) := (hb 2).2
  have hf : f ≤ (b.upper 3 : ℝ) := (hb 3).2
  fin_cases i <;>
    norm_num [contactAffine,cappedContact,coordinates,physicalPoint,sgArea,Bracket.eval,sarea,Rat.cast_sub]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr S.anchors.2.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr S.anchors.2.2.2.2.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr S.anchors.2.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr S.anchors.2.2.2.2.1)]

theorem Core.upper_ref (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {ref : CapRef} {t : Bracket} {sg : Bool} (hc : ref.check tb rs t sg = true) :
    (signedExpr t sg).eval z ≤ (ref.expr b rs).eval z := by
  cases ref with
  | original base =>
    cases base with
    | scalar i =>
      simp only [CapRef.check,UpperReference.check,Bool.and_eq_true,Bool.not_eq_true'] at hc
      have h := endpoint_cast ht (record_sound (S.domain.area_vars 0).1 hr i) hc.1
      simpa [hc.2,CapRef.expr,UpperReference.expr] using h
    | contact i =>
      simp only [CapRef.check,UpperReference.check,absoluteKnown,Bool.and_eq_true,beq_iff_eq] at hc
      rw [signedExpr_eval,signed_areaVars_index t sg ht hc.1.1 hc.1.2,hc.2]
      exact S.contact_cap i
  | affine i =>
    simp only [CapRef.check,absoluteKnown,Bool.and_eq_true,beq_iff_eq] at hc
    rw [signedExpr_eval,signed_areaVars_index t sg ht hc.1.1 hc.1.2,hc.2]
    exact S.contact_affine hb i

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
