module

public import Heilbronn.Ten.OneCorner.TopTriple.EarRelations
public import Heilbronn.Ten.OneCorner.TopTriple.FastPolynomials
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.BarycentricRows
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarReplay

/-! The actual-area endpoints selected by backward reference from each terminal. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (BaryTest Endpoint Relation Seed SupportStep SignedPoly areaVars recordAt select canCut_sound scalarBox scalarBox_sound)

inductive SupportSource
  | relation (r : Relation)
  | pentagon (r : PentagonEars)
  | opposite (r : OppositeEars)

def SupportSource.index (tb : List SFact) : SupportSource → Option Polynomial
  | .relation r => r.index tb true
  | .pentagon r => r.terms.index tb
  | .opposite r => r.terms.index tb

def SupportSource.check (scope : Scope) (box : Box) (tb : List SFact) : SupportSource → Bool
  | .relation r => ordinaryAllowed scope r
  | .pentagon r => r.check scope box tb #[]
  | .opposite r => r.check tb

inductive AreaReason
  | relation (r : Relation)
  | support (src : SupportSource) (step : SupportStep)
  | barycentric (r : BaryTest)

structure AreaStep where
  reason : AreaReason
  sources : List ℕ
  out : Endpoint

def negatePolynomial (p : Polynomial) : Polynomial := p.map fun (q,is) => (-q,is)

private theorem negatePolynomial_eval (p : Polynomial) (x : ℕ → ℝ) :
    (negatePolynomial p).eval x = -p.eval x := by
  induction p with
  | nil => norm_num [negatePolynomial,IntervalCertificate.Polynomial.eval]
  | cons t p ih =>
    obtain ⟨coefficient,is⟩ := t
    simp only [negatePolynomial,IntervalCertificate.Polynomial.eval,List.map_cons,List.sum_cons,Rat.cast_neg,neg_mul] at *
    rw [ih,neg_add]

/-- Reuse the indexed polynomial in both directions of an equality. -/
def relationCut (r : Relation) (p : Polynomial) (facts : List Endpoint) (out : Endpoint) : Bool :=
  let direct := fun _ : Unit => fastScalarCut p facts out
  let reverse := fun _ : Unit => r.equation && fastScalarCut (negatePolynomial p) facts out
  let preferReverse := (p.find? (fun (_,is) => is.contains out.index)).any fun (q,_) =>
    decide (q < 0) == out.lower
  if preferReverse then reverse () || direct () else direct () || reverse ()

private theorem relationCut_eq (r : Relation) (p : Polynomial) (facts : List Endpoint) (out : Endpoint) :
    relationCut r p facts out =
      (fastScalarCut p facts out || r.equation && fastScalarCut (negatePolynomial p) facts out) := by
  dsimp only [relationCut]
  split <;> simp [Bool.or_comm]

def AreaStep.check (scope : Scope) (box : Box) (tb : List SFact) (records : Array Endpoint) (step : AreaStep) : Bool :=
  let facts := select records step.sources
  match step.reason with
  | .relation r =>
    ordinaryAllowed scope r && (r.index tb true).any (fun p => relationCut r p facts step.out)
  | .support r u =>
    r.check scope box tb && r.index tb == some u.polynomial &&
      (u.endpoint (scalarBox facts) step.out || fastScalarCut u.polynomial facts step.out)
  | .barycentric r => r.check tb facts step.out

section

variable {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem SupportSource.sound (S : Setting scope h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {box : Box} (hb : box.Holds (tableCoordinates scope.hasLower x))
    {r : SupportSource} {p : Polynomial} (hc : r.check scope box tb = true) (he : r.index tb = some p) :
    0 ≤ p.eval (areaVars V) := by
  cases r with
  | relation r => exact S.index_nonnegative ht he hc
  | pentagon r =>
    have hzero : ∀ i (hi : i < (#[] : Array Endpoint).size), (#[] : Array Endpoint)[i].Holds (areaVars V) :=
      fun i hi => (Nat.not_lt_zero i hi).elim
    exact r.index_nonneg S.toFrame.domain ht hb hzero hc he
  | opposite r => exact r.index_nonneg S.toFrame.domain ht hc he

theorem Setting.area_step (S : Setting scope h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {box : Box} (hb : box.Holds (tableCoordinates scope.hasLower x))
    {step : AreaStep} {records : Array Endpoint}
    (hs : ∀ e ∈ select records step.sources, e.Holds (areaVars V)) (hc : step.check scope box tb records = true) :
    step.out.Holds (areaVars V) := by
  rcases step with ⟨reason,sources,out⟩
  cases reason with
  | relation r =>
    simp only [AreaStep.check,Bool.and_eq_true] at hc
    cases he : r.index tb true with
    | none => simp [he] at hc
    | some p =>
      have cut := hc.2
      simp only [he,Option.any_some,relationCut_eq,Bool.or_eq_true,Bool.and_eq_true] at cut
      have hn := S.toFrame.domain.area_vars
      rcases cut with cut | ⟨hEq,cut⟩
      · exact canCut_sound hn hs (S.index_nonnegative ht he hc.1)
          (by simpa only [fastScalarCut_eq] using cut)
      · have hi : r.terms.index tb = some p := by
          cases hp : r.premise tb
          · simp [Relation.index,hp] at he
          · simpa [Relation.index,hp] using he
        have hv := SignedPoly.index_sound ht hi
        rw [Relation.eq_zero_of_equation hEq] at hv
        have hp : 0 ≤ (negatePolynomial p).eval (areaVars V) := by
          rw [negatePolynomial_eval,hv,neg_zero]
        exact canCut_sound hn hs hp (by simpa only [fastScalarCut_eq] using cut)
  | support r u =>
    simp only [AreaStep.check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    have hn := S.toFrame.domain.area_vars
    have hp := r.sound S ht hb hc.1.1 hc.1.2
    rcases hc.2 with h | h
    · exact u.endpoint_sound (scalarBox_sound hn hs) (fun i => (hn i).1) hp h
    · exact canCut_sound hn hs hp (by simpa only [fastScalarCut_eq] using h)
  | barycentric r => exact r.sound ht S.toFrame.domain.area_vars hs hc

end

structure AreaStage where
  seeds : List (Seed × ℚ)
  updates : Array AreaStep

def AreaStage.records (stage : AreaStage) : Array Endpoint :=
  (stage.seeds.map fun (kind,v) => kind.endpoint v).toArray ++ stage.updates.map AreaStep.out

def AreaStage.checkStepWith (stage : AreaStage) (scope : Scope) (box : Box) (tb : List SFact)
    (rs : Array Endpoint) (i : ℕ) : Bool :=
  match stage.updates[i]? with
  | none => false
  | some step =>
    step.sources.all (fun j => decide (j < stage.seeds.length+i)) && step.check scope box tb rs

def AreaStage.checkStep (stage : AreaStage) (scope : Scope) (box : Box) (tb : List SFact) (i : ℕ) : Bool :=
  stage.checkStepWith scope box tb stage.records i

def AreaStage.check (stage : AreaStage) (scope : Scope) (box : Box) (tb : List SFact) : Bool :=
  stage.seeds.all (fun (kind,v) => seedCheck scope box tb v kind) &&
    (List.range stage.updates.size).all (stage.checkStep scope box tb)

def AreaStage.checkSlice (stage : AreaStage) (scope : Scope) (box : Box) (tb : List SFact)
    (rs : Array Endpoint) (slice : ℕ × ℕ) : Bool :=
  (List.range' slice.1 slice.2).all (stage.checkStepWith scope box tb rs)

theorem AreaStage.check_of_slices {stage : AreaStage} {scope : Scope} {box : Box} {tb : List SFact}
    (rs : Array Endpoint) (slices : List (ℕ × ℕ)) (hr : rs = stage.records)
    (hc : slices.flatMap (fun (first,count) => List.range' first count) = List.range stage.updates.size)
    (hs : stage.seeds.all (fun (kind,v) => seedCheck scope box tb v kind) = true)
    (hu : slices.all (stage.checkSlice scope box tb rs) = true) : stage.check scope box tb = true := by
  subst rs
  simp only [check,Bool.and_eq_true,hs,true_and]
  rw [← hc,List.all_eq_true]
  intro i hi
  obtain ⟨slice,hm,hi⟩ := List.mem_flatMap.mp hi
  exact List.all_eq_true.mp (List.all_eq_true.mp hu slice hm) i hi

section

variable {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem Setting.area_records (S : Setting scope h c d f Y Z P Q R) {b : Box}
    (hb : b.Holds (tableCoordinates scope.hasLower x)) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {stage : AreaStage} (hc : stage.check scope b tb = true) :
    ∀ i (hi : i < stage.records.size), stage.records[i].Holds (areaVars V) := by
  simp only [AreaStage.check,Bool.and_eq_true,List.all_eq_true] at hc
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hseed : i < stage.seeds.length
    · let r := stage.seeds[i]
      have hd : i < (stage.seeds.map fun (kind,v) => kind.endpoint v).toArray.size := by simpa using hseed
      have he : stage.records[i] = r.1.endpoint r.2 := by
        simp [AreaStage.records,Array.getElem_append_left hd,r]
      rw [he]
      exact seed_sound S.toFrame.domain ht hb (hc.1 r (List.getElem_mem hseed))
    · let j := i-stage.seeds.length
      have hf : j < stage.updates.size := by
        simp [AreaStage.records] at hi
        dsimp [j]
        omega
      have hj : i = stage.seeds.length+j := by dsimp [j]; omega
      let step := stage.updates[j]
      have hs := hc.2 j (List.mem_range.mpr hf)
      simp only [AreaStage.checkStep,AreaStage.checkStepWith,Array.getElem?_eq_getElem hf,Bool.and_eq_true,List.all_eq_true,
        decide_eq_true_eq] at hs
      have he : stage.records[i] = step.out := by
        have hd : (stage.seeds.map fun (kind,v) => kind.endpoint v).toArray.size ≤ i :=
          by simpa using Nat.le_of_not_gt hseed
        simp [AreaStage.records,Array.getElem_append_right hd,step,j]
      rw [he]
      apply S.area_step ht hb _ hs.2
      intro q hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      have hlt : k < i := hj ▸ hs.1 k hk
      have hk' := hlt.trans hi
      simpa [recordAt,Array.getElem?_eq_getElem hk'] using ih k hlt hk'

end

def overlapCheck (rs : Array Endpoint) (first second : ℕ) : Bool :=
  let a := recordAt rs first
  let b := recordAt rs second
  decide (first < rs.size ∧ second < rs.size) &&
    (a.index == b.index) && a.lower && !b.lower && decide (b.value < a.value)

theorem overlap_false {V : ℕ → Point} {rs : Array Endpoint} {p q : ℕ}
    (h : ∀ i (hi : i < rs.size), rs[i].Holds (areaVars V))
    (hc : overlapCheck rs p q = true) : False := by
  simp only [overlapCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hp,hq⟩,index⟩,lo⟩,hi⟩,gap⟩ := hc
  have a : (recordAt rs p).Holds (areaVars V) := by
    simpa [recordAt,Array.getElem?_eq_getElem hp] using h p hp
  have b : (recordAt rs q).Holds (areaVars V) := by
    simpa [recordAt,Array.getElem?_eq_getElem hq] using h q hq
  simp only [Endpoint.Holds,lo,hi,Bool.false_eq_true,ite_true,ite_false,index] at a b
  exact (a.trans b).not_gt (by exact_mod_cast gap)

end Heilbronn.Ten.OneCorner.TopTriple
