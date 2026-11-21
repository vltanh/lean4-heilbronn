module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.SignReplay
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.PositiveRelations
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SupportSteps
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarReplay

/-! Geometric soundness of the scalar fan, affine, occupancy, and support relations. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerBothSides (positiveOrder meshOK)
open Pentagon (areaQuadOK labelsOK_sound atLabels mesh_bounds)
open Cover SignTrace IntervalCertificate
open LowerCentralSidePair

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.relation_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : Relation} (hr : r.premise tb = true) :
    0 ≤ SignedPoly.evaluate r.terms V := by
  by_cases h_equation : r.equation = true
  · rw [Relation.eq_zero_of_equation h_equation]
  cases r with
  | contact i =>
    fin_cases i <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,physicalPoint,coordinates,sarea]
    · exact S.order
    · nlinarith only [mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le
        (sub_nonneg.mpr S.anchors.2.1)]
    · nlinarith only [mul_nonneg (S.anchors.1.trans_le S.anchors.2.1).le
        (sub_nonneg.mpr S.anchors.2.2.2.2.1)]
  | anchorQuad alternate =>
    cases alternate <;>
      norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,physicalPoint,coordinates,sarea] <;>
      nlinarith only [mul_nonneg (sub_nonneg.mpr S.anchors.2.1) (sub_nonneg.mpr S.anchors.2.2.2.2.1)]
  | quad q ps alt =>
    obtain ⟨a,b,c,d⟩ := q
    have hq := S.domain.quad_checked ht (show areaQuadOK tb (a,b,c,d) true ps = true from hr)
    have hsum : sarea (V a) (V b) (V c)+sarea (V a) (V c) (V d) =
        sarea (V a) (V b) (V d)+sarea (V b) (V c) (V d) := by
      unfold sarea
      ring
    cases alt <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,quadArea] at hq ⊢ <;>
      linarith only [hq,hsum]
  | supportPent p sg =>
    obtain ⟨a,b,c,d,e⟩ := p
    simp only [Relation.premise,Bool.and_eq_true] at hr
    have hp := S.domain.pentagon_support ht hr.1 hr.2
    cases sg <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,polarity,sgArea] at hp ⊢ <;>
      nlinarith only [hp]
  | supportQuad q ps sg i =>
    obtain ⟨a,b,c,d⟩ := q
    have hp := S.domain.quad_support ht hr
    cases sg <;> norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,polarity,sgArea,Rat.cast_mul] at hp ⊢ <;>
      nlinarith only [hp]
  | mesh l sg i =>
    have hm := S.domain.mesh_labelled ht (show meshOK tb l sg = true from hr)
    rcases horder : positiveOrder l sg with ⟨a,b,c,y,z,x⟩
    simp only [horder] at hm
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hm.1
    have hsub := S.domain.selection [a,b,c,x,y,z] (by simp) hLt hnd
    have cfg : atLabels V [a,b,c,x,y,z] = ![V a,V b,V c,V x,V y,V z] := by
      funext j
      fin_cases j <;> rfl
    rw [cfg] at hsub
    have ha := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V a) (V b) (V c)
      (S.square_physical ⟨a,hLt a (by simp)⟩) (S.square_physical ⟨b,hLt b (by simp)⟩)
      (S.square_physical ⟨c,hLt c (by simp)⟩)
    rw [triangleArea_eq,abs_of_pos hm.2.1] at ha
    have h' := mesh_bounds hm.2.1 (by linarith only [ha]) hm.2.2 hsub
    fin_cases i <;>
      norm_num [Relation.terms,SignedPoly.evaluate,Bracket.eval,horder,Fin.ext_iff] <;>
      first
      | linarith only [h'.2.1]
      | linarith only [h'.2.2.1]
      | linarith only [h'.2.2.2.1]
      | linarith only [h'.2.2.2.2.2]
  | _ => simp [Relation.equation] at h_equation

theorem Core.index_nonnegative (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : Relation} {sg : Bool} {p : Polynomial}
    (hc : r.index tb sg = some p) : 0 ≤ p.eval (areaVars V) := by
  cases sg
  · simp only [Relation.index,Bool.false_or,Bool.false_eq_true,ite_false] at hc
    split_ifs at hc with h
    simp only [Bool.and_eq_true] at h
    rw [SignedPoly.index_sound ht hc,SignedPoly.negate_eval,Relation.eq_zero_of_equation h.2]
    simp
  · simp only [Relation.index,Bool.true_or,Bool.and_true,ite_true] at hc
    split_ifs at hc with h
    rw [SignedPoly.index_sound ht hc]
    exact S.relation_nonneg ht h

end

theorem Core.support_step {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) tb)
    {r : SupportStep} {rel : Relation} {facts : List Endpoint} {e : Endpoint}
    (hf : ∀ b ∈ facts, b.Holds (areaVars (TwoLowerSideTop.physicalPoint (TwoLowerSideTop.coordinates h c d f Y Z P Q R))))
    (hc : r.check rel tb facts e = true) :
    e.Holds (areaVars (TwoLowerSideTop.physicalPoint (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) := by
  simp only [SupportStep.check,Bool.and_eq_true,beq_iff_eq] at hc
  exact SupportStep.endpoint_sound (scalarBox_sound S.domain.area_vars hf) (fun i => (S.domain.area_vars i).1)
    (S.index_nonnegative ht hc.1) hc.2


end Heilbronn.Ten.OneCorner.LowerCentralBothSides
