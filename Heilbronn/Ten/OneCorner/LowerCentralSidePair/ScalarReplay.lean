module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.BarycentricRows
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SupportSteps

/-! Replay immutable unsigned-area interval endpoints and detect an empty interval. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (insideEither insideEither_sound)

inductive ScalarRule
  | relation (r : Relation)
  | bary (b : BaryTest)
  | support (r : Relation) (b : SupportStep)

structure ScalarStep where
  rule : ScalarRule
  sources : List ℕ
  out : Endpoint

def recordAt (records : Array Endpoint) (i : ℕ) : Endpoint :=
  records[i]?.getD ⟨0,true,0⟩

def select (records : Array Endpoint) (refs : List ℕ) : List Endpoint :=
  refs.map (recordAt records)

private theorem selected_sound {x : ℕ → ℝ} {records : Array Endpoint} {refs : List ℕ}
    (hn : 0 ≤ x 0) (he : ∀ i (hi : i < records.size), records[i].Holds x) :
    ∀ r ∈ select records refs, r.Holds x := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  unfold recordAt
  by_cases h : i < records.size
  · simpa [Array.getElem?_eq_getElem h] using he i h
  · simpa [Array.getElem?_eq_none (Nat.le_of_not_gt h),Endpoint.Holds] using hn

def ScalarRule.check (r : ScalarRule) (tb : List SFact) (facts : List Endpoint) (out : Endpoint) : Bool :=
  match r with
  | .relation r =>
    (r.index tb true).any (fun p => canCut p facts out) ||
      (r.index tb false).any (fun p => canCut p facts out)
  | .bary b => b.check tb facts out
  | .support r b => b.check r tb facts out

def ScalarStep.check (step : ScalarStep) (tb : List SFact) (records : Array Endpoint) : Bool :=
  step.rule.check tb (select records step.sources) step.out

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "A" => areaVars V

theorem Core.scalar_step (S : Core h c d f Y Z P Q R) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {r : ScalarRule} {facts : List Endpoint} {out : Endpoint}
    (hf : ∀ b ∈ facts, b.Holds A) (hc : r.check tb facts out = true) : out.Holds A := by
  cases r with
  | relation r =>
    simp only [ScalarRule.check,Bool.or_eq_true] at hc
    have proof (sg : Bool) (hh : (r.index tb sg).any (fun p => canCut p facts out) = true) :
        out.Holds A := by
      rcases hPoly : r.index tb sg with _ | p
      · simp [hPoly] at hh
      · exact canCut_sound S.domain.area_vars hf (S.index_nonnegative ht hPoly)
          (by simpa [hPoly] using hh)
    exact hc.elim (proof true) (proof false)
  | bary b => exact b.sound ht S.domain.area_vars hf hc
  | support r b => exact S.support_step ht hf hc


end

inductive ScalarEnd
  | interval (lo hi : ℕ)
  | baryZero (b : BaryTest) (refs : List ℕ)
  | fanBudget (t : Bracket) (r : ℕ) (refs : List ℕ)

def ScalarEnd.check (e : ScalarEnd) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  match e with
  | .interval lo hi =>
    let x := recordAt rs lo
    let y := recordAt rs hi
    (x.index == y.index) && x.lower && !y.lower && decide (y.value < x.value)
  | .baryZero r refs =>
    (r.point == r.start || r.point == r.finish) &&
      (r.upperAt tb (scalarBox (select rs refs))).any (fun q => decide (q < 0))
  | .fanBudget (a,b,c) r refs =>
    let box := scalarBox (select rs refs)
    valid (a,b,c) && valid (b,c,r) && valid (c,a,r) && valid (a,b,r) &&
      insideEither tb (a,b,c) r &&
      decide (box.2 (areaIndex (a,b,c)) <
        box.1 (areaIndex (b,c,r))+box.1 (areaIndex (c,a,r))+box.1 (areaIndex (a,b,r)))

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "A" => areaVars V

theorem Core.scalar_end (S : Core h c d f Y Z P Q R) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {records : Array Endpoint} {e : ScalarEnd}
    (hr : ∀ i (hi : i < records.size), records[i].Holds A)
    (hc : e.check tb records = true) : False := by
  have base := S.domain.area_vars
  have hb (refs) := scalarBox_sound base (selected_sound (refs := refs) (base 0).1 hr)
  cases e with
  | interval i j =>
    simp only [ScalarEnd.check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at hc
    have h₁ := selected_sound (refs := [i]) (base 0).1 hr (recordAt records i) (by simp [select])
    have h₂ := selected_sound (refs := [j]) (base 0).1 hr (recordAt records j) (by simp [select])
    simp only [Endpoint.Holds,hc.1.1.2,hc.1.2,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
    rw [hc.1.1.1] at h₁
    exact (not_lt_of_ge (h₁.trans h₂)) (by exact_mod_cast hc.2)
  | baryZero u refs =>
    simp only [ScalarEnd.check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    rcases he : u.upperAt tb (scalarBox (select records refs)) with _ | q
    · simp [he] at hc
    have hq : q < 0 := by simpa [he] using hc.2
    have h := u.upperAt_sound ht (hb refs) he
    obtain hrel | hrel := hc.1
    · simp only [BaryTest.target,Bracket.eval,hrel,sarea_self₁₃] at h
      cases u.sign <;> simp [sgArea] at h <;> exact (not_lt_of_ge h) (by exact_mod_cast hq)
    · simp only [BaryTest.target,Bracket.eval,hrel,sarea_self₂₃] at h
      cases u.sign <;> simp [sgArea] at h <;> exact (not_lt_of_ge h) (by exact_mod_cast hq)
  | fanBudget t r refs =>
    obtain ⟨a,b,c⟩ := t
    simp only [ScalarEnd.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hT,hU⟩,hV⟩,hW⟩,hin⟩,hnum⟩ := hc
    have h₁ := (hb refs (areaIndex (a,b,c))).2
    have h₂ := (hb refs (areaIndex (b,c,r))).1
    have h₃ := (hb refs (areaIndex (c,a,r))).1
    have h₄ := (hb refs (areaIndex (a,b,r))).1
    rw [areaVars_index _ hT] at h₁
    rw [areaVars_index _ hU] at h₂
    rw [areaVars_index _ hV] at h₃
    rw [areaVars_index _ hW] at h₄
    have ht' := fan_budget h₁ (insideEither_sound ht hin) h₂ h₃ h₄
    exact (not_lt_of_ge ht') (by exact_mod_cast hnum)

end

structure ScalarLeaf where
  initial : List (Seed × ℚ)
  updates : List ScalarStep
  conclusion : ScalarEnd

def ScalarLeaf.records (l : ScalarLeaf) : Array Endpoint :=
  ((l.initial.map (fun x => Seed.endpoint x.1 x.2)) ++ l.updates.map ScalarStep.out).toArray

/-- Every source reference must precede the update. The common record array gives
each source its immutable value without rebuilding the record array for every step. -/
def ScalarLeaf.checkStep (l : ScalarLeaf) (tb : List SFact) (j : ℕ) : Bool :=
  match l.updates[j]? with
  | none => false
  | some step => step.sources.all (fun i => decide (i < l.initial.length+j)) && step.check tb l.records

def ScalarLeaf.check (l : ScalarLeaf) (tb : List SFact) : Bool :=
  l.initial.all (fun (s,c) => s.check tb c) &&
    (List.range l.updates.length).all (l.checkStep tb) &&
    l.conclusion.check tb l.records

def ScalarLeaf.checkSlice (l : ScalarLeaf) (tb : List SFact) (slice : ℕ × ℕ) : Bool :=
  (List.range' slice.1 slice.2).all (l.checkStep tb)

theorem ScalarLeaf.check_of_slices (l : ScalarLeaf) (tb : List SFact) (ss : List (ℕ × ℕ))
    (hcover : ss.flatMap (fun (first,count) => List.range' first count) = List.range l.updates.length)
    (hseed : l.initial.all (fun (s,c) => s.check tb c) = true)
    (hsteps : ss.all (l.checkSlice tb) = true)
    (hend : l.conclusion.check tb l.records = true) : l.check tb = true := by
  simp only [ScalarLeaf.check,Bool.and_eq_true,hseed,hend,and_true,true_and]
  rw [← hcover,List.all_eq_true]
  intro i hi
  obtain ⟨slice,hs,hi⟩ := List.mem_flatMap.mp hi
  exact List.all_eq_true.mp (List.all_eq_true.mp hsteps slice hs) i hi

private theorem ScalarLeaf.records_size (l : ScalarLeaf) : l.records.size = l.initial.length+l.updates.length := by
  simp [ScalarLeaf.records]

theorem Core.scalar_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {l : ScalarLeaf} (hc : l.check tb = true) : False := by
  simp only [ScalarLeaf.check,Bool.and_eq_true,List.all_eq_true] at hc
  apply S.scalar_end ht ?_ hc.2
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hseed : i < l.initial.length
    · let v := l.initial[i]
      have he : l.records[i] = v.1.endpoint v.2 := by
        have hv : i < (l.initial.map (fun x => Seed.endpoint x.1 x.2)).length := by simpa using hseed
        simp [ScalarLeaf.records,List.getElem_append_left hv,v]
      rw [he]
      exact S.seed_sound ht (hc.1.1 v (List.getElem_mem hseed))
    · let j := i-l.initial.length
      have hf : j < l.updates.length := by
        rw [ScalarLeaf.records_size] at hi
        dsimp [j]
        omega
      have hj : i = l.initial.length+j := by dsimp [j]; omega
      let step := l.updates[j]
      have hp := hc.1.2 j (List.mem_range.mpr hf)
      simp only [ScalarLeaf.checkStep,List.getElem?_eq_getElem hf,Bool.and_eq_true,List.all_eq_true,
        decide_eq_true_eq] at hp
      have eq : l.records[i] = step.out := by
        have hv : (l.initial.map (fun x => Seed.endpoint x.1 x.2)).length ≤ i := by
          simpa using Nat.le_of_not_gt hseed
        simp [ScalarLeaf.records,List.getElem_append_right hv,step,j]
      rw [eq]
      apply S.scalar_step ht _ hp.2
      intro a ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      have hlt : k < i := hj ▸ hp.1 k hk
      have hl : k < l.records.size := hlt.trans hi
      simpa [recordAt,Array.getElem?_eq_getElem hl] using ih k hlt hl

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
