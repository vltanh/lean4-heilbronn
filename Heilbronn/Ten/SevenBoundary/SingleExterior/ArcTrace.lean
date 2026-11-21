module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcGeometry

/-! Checked traces interleaving determinant identities and capacity deductions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open Cover SignTrace
open SameUpperCap (capHull)
open Nine.QuadrilateralHull (InQuad)
open OneCorner.Pentagon (hasSign hasSign_sound quadInside quadInside_sound)

structure DiagonalRule where
  i : Fin 8
  j : Fin 8
  k : Fin 8
  l : Fin 8
  firstPositive : Bool

def DiagonalRule.valid (r : DiagonalRule) (tb : List SFact) : Bool :=
  decide (r.i ≠ r.j ∧ r.j ≠ r.k ∧ r.i ≠ r.k ∧ r.k ≠ r.l ∧ r.i ≠ r.l) &&
    TriangleCeilings.allowed (r.i,r.j,r.k) (69/100) &&
    TriangleCeilings.allowed (r.i,r.k,r.l) (69/100) &&
    quadInside tb (r.i.val,r.j.val,r.k.val,r.l.val) 8 &&
    quadInside tb (r.i.val,r.j.val,r.k.val,r.l.val) 9 &&
    hasSign tb (r.i.val,8,9) r.firstPositive &&
    hasSign tb (r.k.val,8,9) (!r.firstPositive)

def DiagonalRule.facts (r : DiagonalRule) : List SFact :=
  [orient r.i.val r.k.val 8 (!r.firstPositive),orient r.i.val r.k.val 9 r.firstPositive]

structure CapacityRule where
  i : Fin 8
  j : Fin 8
  k : Fin 8
  knownO : Bool

def CapacityRule.occupant (r : CapacityRule) : ℕ := if r.knownO then 8 else 9
def CapacityRule.other (r : CapacityRule) : ℕ := if r.knownO then 9 else 8

def CapacityRule.valid (r : CapacityRule) (tb : List SFact) : Bool :=
  decide (r.i ≠ r.j ∧ r.j ≠ r.k ∧ r.i ≠ r.k) &&
    TriangleCeilings.allowed (r.i,r.j,r.k) (69/100) &&
    hasSign tb (r.i.val,r.j.val,r.occupant) true &&
    hasSign tb (r.j.val,r.k.val,r.occupant) true &&
    hasSign tb (r.k.val,r.i.val,r.occupant) true &&
    hasSign tb (r.j.val,r.k.val,r.other) true &&
    hasSign tb (r.k.val,r.i.val,r.other) true

def CapacityRule.fact (r : CapacityRule) : SFact :=
  orient r.i.val r.j.val r.other false

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "W" => (TopThreeFive.realPoint (TopThreeFive.coordinates a h b c d e f G O P))

theorem DiagonalRule.sound (S : Setting a h b c d e f G O P)
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) {r : DiagonalRule}
    (hr : r.valid tb = true) : AllHold (SFact.Holds W) r.facts := by
  simp only [DiagonalRule.valid,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨hd,hABC⟩,hACD⟩,hO⟩,hP⟩,h₁⟩,h₂⟩ := hr
  have o₀ := quadInside_sound ht hO
  have p₀ := quadInside_sound ht hP
  change InQuad O (W r.i.val) (W r.j.val) (W r.k.val) (W r.l.val) at o₀
  change InQuad P (W r.i.val) (W r.j.val) (W r.k.val) (W r.l.val) at p₀
  simp only [TopThreeFive.realPoint_hull] at o₀ p₀
  have p₁ : OrientHolds r.firstPositive (sarea (W r.i.val) O P) := hasSign_sound ht h₁
  have p₂ : OrientHolds (!r.firstPositive) (sarea (W r.k.val) O P) := hasSign_sound ht h₂
  simp only [TopThreeFive.realPoint_hull] at p₁ p₂
  obtain ⟨ho,hp⟩ := oriented_long_diagonal S hd hABC hACD o₀ p₀ _ p₁ p₂
  intro u hu
  simp only [DiagonalRule.facts,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · apply Bracket.fact_intro (r.i.val,r.k.val,8)
    change OrientHolds _ (sarea (W r.i.val) (W r.k.val) O)
    simpa only [TopThreeFive.realPoint_hull] using ho
  · apply Bracket.fact_intro (r.i.val,r.k.val,9)
    change OrientHolds _ (sarea (W r.i.val) (W r.k.val) P)
    simpa only [TopThreeFive.realPoint_hull] using hp

theorem CapacityRule.sound (S : Setting a h b c d e f G O P)
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) {r : CapacityRule}
    (hr : r.valid tb = true) : SFact.Holds W r.fact := by
  simp only [CapacityRule.valid,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨hd,hcap⟩,ha⟩,hb⟩,hc⟩,h₁⟩,h₂⟩ := hr
  have a₀ : 0 < sarea (W r.i.val) (W r.j.val) (W r.occupant) := hasSign_sound ht ha
  have b₀ : 0 < sarea (W r.j.val) (W r.k.val) (W r.occupant) := hasSign_sound ht hb
  have c₀ : 0 < sarea (W r.k.val) (W r.i.val) (W r.occupant) := hasSign_sound ht hc
  have d₀ : 0 < sarea (W r.j.val) (W r.k.val) (W r.other) := hasSign_sound ht h₁
  have e₀ : 0 < sarea (W r.k.val) (W r.i.val) (W r.other) := hasSign_sound ht h₂
  have hx : W r.occupant = if r.knownO then O else P := by
    cases h : r.knownO <;> simp [CapacityRule.occupant,h,TopThreeFive.realPoint,TopThreeFive.coordinates]
  have hy : W r.other = if r.knownO then P else O := by
    cases h : r.knownO <;> simp [CapacityRule.other,h,TopThreeFive.realPoint,TopThreeFive.coordinates]
  simp only [TopThreeFive.realPoint_hull,hx,hy] at a₀ b₀ c₀ d₀ e₀
  have hs := capacity_last_edge S hd hcap _ ⟨a₀,b₀,c₀⟩ d₀ e₀
  apply Bracket.fact_intro (r.i.val,r.j.val,r.other)
  change sarea (W r.i.val) (W r.j.val) (W r.other) < 0
  simpa only [TopThreeFive.realPoint_hull,hy] using hs

inductive ArcStep
  | plucker (rule : Plucker) (expected : SFact)
  | diagonal (rule : DiagonalRule)
  | capacity (rule : CapacityRule)

def ArcStep.run (tb : List SFact) : ArcStep → Option (List SFact)
  | .plucker rule f => if rule.infer tb == some f then some (f :: tb) else none
  | .diagonal rule => if rule.valid tb then some (rule.facts ++ tb) else none
  | .capacity rule => if rule.valid tb then some (rule.fact :: tb) else none

def arcTrace (tb : List SFact) : List ArcStep → Option (List SFact)
  | [] => some tb
  | step :: steps => (step.run tb).bind fun ts => arcTrace ts steps

theorem ArcStep.sound (S : Setting a h b c d e f G O P)
    {tb ts : List SFact} (ht : AllHold (SFact.Holds W) tb) {step : ArcStep}
    (hs : step.run tb = some ts) : AllHold (SFact.Holds W) ts := by
  cases step with
  | plucker r t =>
    simp only [ArcStep.run,beq_iff_eq] at hs
    split_ifs at hs with he
    obtain rfl := Option.some.inj hs
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Plucker.infer_sound ht he
    · exact ht f hf
  | diagonal r =>
    simp only [ArcStep.run] at hs
    split_ifs at hs with he
    obtain rfl := Option.some.inj hs
    exact (r.sound S ht he).append ht
  | capacity r =>
    simp only [ArcStep.run] at hs
    split_ifs at hs with he
    obtain rfl := Option.some.inj hs
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact r.sound S ht he
    · exact ht f hf

theorem arcTrace_sound (S : Setting a h b c d e f G O P)
    {tb done : List SFact} (ht : AllHold (SFact.Holds W) tb) {trace : List ArcStep}
    (he : arcTrace tb trace = some done) : AllHold (SFact.Holds W) done := by
  induction trace generalizing tb with
  | nil =>
    obtain rfl := Option.some.inj he
    exact ht
  | cons step trace ih =>
    rcases hs : step.run tb with _ | ts
    · simp [arcTrace,hs] at he
    · exact ih (ArcStep.sound S ht hs) (by simpa [arcTrace,hs] using he)

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
