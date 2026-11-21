module

public import Heilbronn.Ten.OneCorner.TopTriple.SignSteps
public import Heilbronn.Ten.OneCorner.TopTriple.CoordinateStage

/-! A stage establishes its new coordinate box from its inherited box and path signs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Domain areaVars Endpoint recordAt select ScalarEnd scalarBox scalarBox_sound
  BaryTest valid areaIndex areaVars_index fan_budget)
open Pentagon (insideEither_sound)

def listSlice {α : Type} (xs : List α) (slice : ℕ × ℕ) : List α :=
  (xs.drop slice.1).take slice.2

theorem list_all_of_slices {α : Type} {xs : List α} {check : α → Bool} (slices : List (ℕ × ℕ))
    (hcover : slices.flatMap (listSlice xs) = xs)
    (hc : slices.all (fun s => (listSlice xs s).all check) = true) : xs.all check = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨s,hs,he'⟩ := List.mem_flatMap.mp (hcover.symm ▸ he)
  exact List.all_eq_true.mp (List.all_eq_true.mp hc s hs) e he'

structure Stage where
  signs : List SignStep
  area : AreaStage
  coordinate : CoordinateStage

def Stage.check (scope : Scope) (b : Box) (tb : List SFact) (stage : Stage) : Bool :=
  match replaySigns scope b tb stage.signs with
  | none => false
  | some tf => stage.area.check scope b tf && stage.coordinate.check scope b tf stage.area.records

theorem Stage.check_of_parts {scope : Scope} {b : Box} {tb tf : List SFact} {s : Stage}
    (hs : replaySigns scope b tb s.signs = some tf) (ha : s.area.check scope b tf = true)
    (hc : s.coordinate.check scope b tf s.area.records = true) : s.check scope b tb = true := by
  simp [check,hs,ha,hc]

theorem Stage.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {b : Box} {tb : List SFact}
    (hb : b.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {stage : Stage} (hc : stage.check scope b tb = true) :
    stage.coordinate.final.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)) := by
  rcases he : replaySigns scope b tb stage.signs with _ | tf
  · simp [check,he] at hc
  simp only [check,he,Bool.and_eq_true] at hc
  have htf := replaySigns_sound S.toFrame.domain hb ht he
  exact stage.coordinate.sound S htf (S.area_records hb htf hc.1) hb hc.2

structure GeometricLeaf where
  signs : List SignStep
  terminal : GeometryEnd

def GeometricLeaf.check (scope : Scope) (b : Box) (tb : List SFact) (l : GeometricLeaf) : Bool :=
  (replaySigns scope b tb l.signs).any (fun tf => l.terminal.check scope b tf)

theorem GeometricLeaf.check_of_parts {scope : Scope} {b : Box} {tb tf : List SFact} {l : GeometricLeaf}
    (hs : replaySigns scope b tb l.signs = some tf)
    (hc : l.terminal.check scope b tf = true) : l.check scope b tb = true := by
  simp [check,hs,hc]

theorem GeometricLeaf.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {b : Box} {tb : List SFact}
    (hb : b.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {l : GeometricLeaf} (hc : l.check scope b tb = true) : False := by
  rcases he : replaySigns scope b tb l.signs with _ | tf
  · simp [check,he] at hc
  exact l.terminal.sound S.toFrame.domain hb (replaySigns_sound S.toFrame.domain hb ht he)
    (by simpa [check,he] using hc)

private theorem selected_sound {x : ℕ → ℝ} {records : Array Endpoint} {refs : List ℕ}
    (hn : 0 ≤ x 0) (he : ∀ i (hi : i < records.size), records[i].Holds x) :
    ∀ r ∈ select records refs, r.Holds x := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  unfold recordAt
  by_cases h : i < records.size
  · simpa [Array.getElem?_eq_getElem h] using he i h
  · simpa [Array.getElem?_eq_none (Nat.le_of_not_gt h),Endpoint.Holds] using hn

private theorem scalar_end_sound {V : ℕ → Point} (S : Domain V)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {records : Array Endpoint} {e : ScalarEnd}
    (hr : ∀ i (hi : i < records.size), records[i].Holds (areaVars V))
    (hc : e.check tb records = true) : False := by
  have base := S.area_vars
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

structure AreaLeaf where
  signs : List SignStep
  area : AreaStage
  terminal : ScalarEnd

def AreaLeaf.check (scope : Scope) (b : Box) (tb : List SFact) (l : AreaLeaf) : Bool :=
  (replaySigns scope b tb l.signs).any fun tf =>
    l.area.check scope b tf && l.terminal.check tf l.area.records

theorem AreaLeaf.check_of_parts {scope : Scope} {b : Box} {tb tf : List SFact} {l : AreaLeaf}
    (hs : replaySigns scope b tb l.signs = some tf) (ha : l.area.check scope b tf = true)
    (hc : l.terminal.check tf l.area.records = true) : l.check scope b tb = true := by
  simp [check,hs,ha,hc]

theorem AreaLeaf.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {b : Box} {tb : List SFact}
    (hb : b.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {l : AreaLeaf} (hc : l.check scope b tb = true) : False := by
  rcases he : replaySigns scope b tb l.signs with _ | tf
  · simp [check,he] at hc
  have htf := replaySigns_sound S.toFrame.domain hb ht he
  simp only [check,he,Option.any_some,Bool.and_eq_true] at hc
  exact scalar_end_sound S.toFrame.domain htf (S.area_records hb htf hc.1) hc.2

end Heilbronn.Ten.OneCorner.TopTriple
