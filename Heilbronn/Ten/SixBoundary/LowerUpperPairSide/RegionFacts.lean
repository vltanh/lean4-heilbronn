module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionCuts

/-! Finite sign inference from the permitted pairs of upper regions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace

def orderedChords : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun i => (List.finRange 7).map (i, ·)

def Region.chordFacts (r : Region) (p : Fin 3) : List SFact :=
  orderedChords.filterMap fun (i,j) =>
    if i ≠ j ∧ (r.labels.all fun k => decide (k = i ∨ k = j ∨ cyclic i j k)) = true
    then some (Bracket.fact ((hullLabel i).val,(hullLabel j).val,6+p.val) true)
    else none

def regionPairs (u v : Fin 7) : List (List SFact) :=
  let regions : List Region := [.central,.right,.left]
  regions.flatMap fun q => regions.filterMap fun r =>
    if regionPairOK u v q r then some (q.chordFacts 1 ++ r.chordFacts 2) else none

def compatibleFact (tb : List SFact) (fact : SFact) : Bool :=
  match lookup tb fact.1 with
  | none => true
  | some b => b == fact.2

def compatibleRows (tb : List SFact) (rows : List (List SFact)) : List (List SFact) :=
  rows.filter fun row => row.all (compatibleFact tb)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "W" => pointAt a h b c e f X

theorem Setting.region_facts (S : Setting a h b c e f X) (p : Fin 3) {r : Region}
    (hp : r.Contains V (interiorPt X p)) : AllHold (SFact.Holds W) (r.chordFacts p) := by
  intro f hf
  obtain ⟨⟨i,j⟩,_,h⟩ := List.mem_filterMap.mp hf
  simp only at h
  split at h
  swap
  · contradiction
  rename_i hvalid
  cases Option.some.inj h
  have hi := S.region_chord p hp hvalid.1
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp hvalid.2 k hk))
  apply Bracket.fact_intro
  change 0 < sarea (W (hullLabel i).val) (W (hullLabel j).val) (W (6+p.val))
  rw [pointAt_fin,pointAt_fin]
  have hp' : W (6+p.val) = interiorPt X p := by fin_cases p <;> rfl
  rw [hp']
  exact hi

private theorem compatible_of_holds {P : ℕ → Point} {tb : List SFact} {f : SFact}
    (ht : AllHold (SFact.Holds P) tb) (hf : SFact.Holds P f) : compatibleFact tb f = true := by
  obtain ⟨t,sg⟩ := f
  cases he : lookup tb t with
  | none => simp [compatibleFact,he]
  | some b =>
    have hh := lookup_sound ht he
    simp only [compatibleFact,he,beq_iff_eq]
    rcases t with ⟨i,j,k⟩
    cases b <;> cases sg <;>
      simp only [SFact.Holds,OrientHolds,ite_false,ite_true,Bool.true_eq_false,Bool.false_eq_true] at hf hh ⊢
    all_goals linarith only [hf,hh]

theorem Setting.exists_region_row (S : Setting a h b c e f X) {u v : Fin 7}
    (hc : Crosses V (X 1) (X 2) u v) {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) :
    ∃ row ∈ compatibleRows tb (regionPairs u v), AllHold (SFact.Holds W) row := by
  obtain ⟨q,hq⟩ := S.region_placement 1
  obtain ⟨r,hr⟩ := S.region_placement 2
  let row := q.chordFacts 1 ++ r.chordFacts 2
  have hf : AllHold (SFact.Holds W) row := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact S.region_facts 1 hq _ h
    · exact S.region_facts 2 hr _ h
  have hrow : row ∈ regionPairs u v := by
    have hq' : q ∈ ([.central,.right,.left] : List Region) := by cases q <;> decide
    have hr' : r ∈ ([.central,.right,.left] : List Region) := by cases r <;> decide
    have hOK := S.region_pair_ok hc hq hr
    apply List.mem_flatMap.mpr
    exact ⟨q,hq',List.mem_filterMap.mpr ⟨r,hr',by simp [row,hOK]⟩⟩
  refine ⟨row,List.mem_filter.mpr ⟨hrow,?_⟩,hf⟩
  exact List.all_eq_true.mpr (fun f hm => compatible_of_holds ht (hf f hm))

theorem Setting.region_deduction (S : Setting a h b c e f X) {u v : Fin 7}
    (hc : Crosses V (X 1) (X 2) u v) {tb : List SFact} (ht : AllHold (SFact.Holds W) tb)
    (fact : SFact) (hf : (compatibleRows tb (regionPairs u v)).all (·.contains fact) = true) :
    SFact.Holds W fact := by
  obtain ⟨row,hr,h⟩ := S.exists_region_row hc ht
  exact h fact (List.contains_iff_mem.mp (List.all_eq_true.mp hf row hr))

theorem Setting.no_region_pair (S : Setting a h b c e f X) {u v : Fin 7}
    (hc : Crosses V (X 1) (X 2) u v) {tb : List SFact} (ht : AllHold (SFact.Holds W) tb)
    (hf : compatibleRows tb (regionPairs u v) = []) : False := by
  obtain ⟨row,hr,_⟩ := S.exists_region_row hc ht
  simp [hf] at hr

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
