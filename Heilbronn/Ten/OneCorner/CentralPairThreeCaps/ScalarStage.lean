module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.AreaCaps
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarReplay

/-! Immutable area bounds for the three-cap branches and their physical factor sources. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (SignedPoly Relation ScalarStep Endpoint Seed ScalarBox areaVars areaIndex recordAt select
  canCut canCut_sound scalarBox_sound)
open Pentagon (areaQuadOK quadCost)
open Nine.QuadrilateralHull (quadArea)
open Cover SignTrace IntervalCertificate

def admissible : Relation → Bool
  | .contact .. | .anchorQuad .. | .quad .. => true
  | r => r.equation

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "A" => areaVars V

theorem Core.relation_nonneg (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : Relation} (hr : r.premise tb = true) (ha : admissible r = true) :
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
  | _ => simp [admissible,Relation.equation] at *

theorem Core.index_nonnegative (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : Relation} {sg : Bool} {p : Polynomial}
    (hc : r.index tb sg = some p) (ha : admissible r = true) : 0 ≤ p.eval (areaVars V) := by
  cases sg
  · simp only [Relation.index,Bool.false_or,Bool.false_eq_true,ite_false] at hc
    split_ifs at hc with h
    simp only [Bool.and_eq_true] at h
    rw [SignedPoly.index_sound ht hc,SignedPoly.negate_eval,Relation.eq_zero_of_equation h.2]
    simp
  · simp only [Relation.index,Bool.true_or,Bool.and_true,ite_true] at hc
    split_ifs at hc with h
    rw [SignedPoly.index_sound ht hc]
    exact S.relation_nonneg ht h ha



def admissibleStep (step : ScalarStep) : Bool :=
  match step.rule with
  | .relation r => admissible r
  | _ => false

theorem Core.step_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {step : ScalarStep} {rs : Array Endpoint}
    (hf : ∀ b ∈ select rs step.sources, b.Holds A) (hc : step.check tb rs = true)
    (ha : admissibleStep step = true) : step.out.Holds A := by
  rcases step with ⟨rule,refs,out⟩
  cases rule with
  | relation r =>
    simp only [LowerCentralSidePair.ScalarStep.check,LowerCentralSidePair.ScalarRule.check,Bool.or_eq_true] at hc
    have proof (sg : Bool) (hh : (r.index tb sg).any (fun p => canCut p (select rs refs) out) = true) :
        out.Holds A := by
      rcases hPoly : r.index tb sg with _ | p
      · simp [hPoly] at hh
      · exact canCut_sound S.domain.area_vars hf (S.index_nonnegative ht hPoly ha)
          (by simpa [hPoly] using hh)
    exact hc.elim (proof true) (proof false)
  | _ => cases ha

end

structure ScalarStage where
  initial : List (Seed × ℚ)
  updates : List ScalarStep

def ScalarStage.records (l : ScalarStage) : Array Endpoint :=
  ((l.initial.map (fun x => Seed.endpoint x.1 x.2)) ++ l.updates.map ScalarStep.out).toArray

/-- Every source reference must precede the update. The common record array gives
each source its immutable value without rebuilding the record array for every step. -/
def ScalarStage.checkStep (l : ScalarStage) (tb : List SFact) (j : ℕ) : Bool :=
  match l.updates[j]? with
  | none => false
  | some step => step.sources.all (fun i => decide (i < l.initial.length+j)) && admissibleStep step && step.check tb l.records

def ScalarStage.check (l : ScalarStage) (tb : List SFact) : Bool :=
  l.initial.all (fun (s,c) => seedCheck s tb c) &&
    (List.range l.updates.length).all (l.checkStep tb)

def ScalarStage.checkSlice (l : ScalarStage) (tb : List SFact) (slice : ℕ × ℕ) : Bool :=
  (List.range' slice.1 slice.2).all (l.checkStep tb)

theorem ScalarStage.check_of_slices (l : ScalarStage) (tb : List SFact) (ss : List (ℕ × ℕ))
    (hcover : ss.flatMap (fun (first,count) => List.range' first count) = List.range l.updates.length)
    (hseed : l.initial.all (fun (s,c) => seedCheck s tb c) = true)
    (hsteps : ss.all (l.checkSlice tb) = true) : l.check tb = true := by
  simp only [ScalarStage.check,Bool.and_eq_true,hseed,true_and]
  rw [← hcover,List.all_eq_true]
  intro i hi
  obtain ⟨slice,hs,hi⟩ := List.mem_flatMap.mp hi
  exact List.all_eq_true.mp (List.all_eq_true.mp hsteps slice hs) i hi

private theorem ScalarStage.records_size (l : ScalarStage) : l.records.size = l.initial.length+l.updates.length := by
  simp [ScalarStage.records]

theorem Core.scalar_sound {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {l : ScalarStage} (hc : l.check tb = true) :
    ∀ i (hi : i < l.records.size), l.records[i].Holds (areaVars (physicalPoint (coordinates h c d f Y Z P Q R))) := by
  simp only [ScalarStage.check,Bool.and_eq_true,List.all_eq_true] at hc
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hseed : i < l.initial.length
    · let v := l.initial[i]
      have he : l.records[i] = v.1.endpoint v.2 := by
        have hv : i < (l.initial.map (fun x => Seed.endpoint x.1 x.2)).length := by simpa using hseed
        simp [ScalarStage.records,List.getElem_append_left hv,v]
      rw [he]
      exact S.seed_sound ht (hc.1 v (List.getElem_mem hseed))
    · let j := i-l.initial.length
      have hf : j < l.updates.length := by
        rw [ScalarStage.records_size] at hi
        dsimp [j]
        omega
      have hj : i = l.initial.length+j := by dsimp [j]; omega
      let step := l.updates[j]
      have hp := hc.2 j (List.mem_range.mpr hf)
      simp only [ScalarStage.checkStep,List.getElem?_eq_getElem hf,Bool.and_eq_true,List.all_eq_true,
        decide_eq_true_eq] at hp
      have eq : l.records[i] = step.out := by
        have hv : (l.initial.map (fun x => Seed.endpoint x.1 x.2)).length ≤ i := by
          simpa using Nat.le_of_not_gt hseed
        simp [ScalarStage.records,List.getElem_append_right hv,step,j]
      rw [eq]
      apply S.step_sound ht _ hp.2 hp.1.2
      intro a ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      have hlt : k < i := hj ▸ hp.1.1 k hk
      have hl : k < l.records.size := hlt.trans hi
      simpa [recordAt,Array.getElem?_eq_getElem hl] using ih k hlt hl


end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
