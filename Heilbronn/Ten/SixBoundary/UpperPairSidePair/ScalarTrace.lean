module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.BarycentricRows

/-! Replay the scalar refinements using precisely the earlier facts named in each row. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace

open IntervalCertificate
open Cover SignTrace
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Endpoint canCut canCut_sound BaryTest areaVars)

/-- A relation supplies one nonnegative polynomial from a finite list.
An equality contributes either sign as a one-element list. -/
abbrev Clause := List Polynomial

def Clause.Holds (x : ℕ → ℝ) (c : Clause) : Prop :=
  ∃ p ∈ c, 0 ≤ p.eval x

inductive Rule
  | polynomial (relation : ℕ)
  | barycentric (test : BaryTest)

structure Step where
  rule : Rule
  premises : List ℕ
  bound : Endpoint

def references (known : List Endpoint) : List ℕ → Option (List Endpoint)
  | [] => some []
  | i::is => do
    let e ← known[i]?
    let tail ← references known is
    return e::tail

theorem references_sound {known fs : List Endpoint} {ids : List ℕ}
    (h : references known ids = some fs) : ∀ e ∈ fs, e ∈ known := by
  induction ids generalizing fs with
  | nil =>
    have he : fs = [] := by simpa [references,eq_comm] using h
    simp [he]
  | cons i is ih =>
    cases hh : known[i]? with
    | none => simp [references,hh] at h
    | some b =>
      cases ht : references known is with
      | none => simp [references,hh,ht] at h
      | some l =>
        have he : b::l = fs := by simpa [references,hh,ht] using h
        rw [← he]
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_of_getElem? hh
        · exact ih ht e he

def Step.check (tb : List SFact) (rs : List Clause) (known : List Endpoint) (s : Step) : Bool :=
  match references known s.premises with
  | none => false
  | some fs =>
    match s.rule with
    | .polynomial r =>
      match rs[r]? with
      | some c => c.all (fun p => canCut p fs s.bound)
      | none => false
    | .barycentric r => r.check tb fs s.bound

theorem Step.sound {tb : List SFact} {rs : List Clause} {known : List Endpoint}
    {s : Step} {V : ℕ → Point} (ht : AllHold (SFact.Holds V) tb)
    (hx : ∀ i, 0 ≤ areaVars V i ∧ areaVars V i ≤ 1)
    (hr : ∀ c ∈ rs, c.Holds (areaVars V)) (hk : ∀ b ∈ known, b.Holds (areaVars V))
    (h : s.check tb rs known = true) : s.bound.Holds (areaVars V) := by
  cases hs : references known s.premises with
  | none => simp [Step.check,hs] at h
  | some fs =>
    have hf : ∀ e ∈ fs, e.Holds (areaVars V) := fun e he => hk e (references_sound hs e he)
    cases hd : s.rule with
    | polynomial i =>
      cases he : rs[i]? with
      | none => simp [Step.check,hs,hd,he] at h
      | some c =>
        obtain ⟨p,hp,hp₀⟩ := hr c (List.mem_of_getElem? he)
        simp only [Step.check,hs,hd,he,List.all_eq_true] at h
        exact canCut_sound hx hf hp₀ (h p hp)
    | barycentric r =>
      exact r.sound ht hx hf (by simpa only [Step.check,hs,hd] using h)

def replay (tb : List SFact) (rs : List Clause) (known : List Endpoint) : List Step → Option (List Endpoint)
  | [] => some known
  | s::ss => if s.check tb rs known then replay tb rs (s.bound::known) ss else none

theorem replay_sound {tb : List SFact} {rs : List Clause} {known out : List Endpoint}
    {steps : List Step} {V : ℕ → Point} (ht : AllHold (SFact.Holds V) tb)
    (hx : ∀ i, 0 ≤ areaVars V i ∧ areaVars V i ≤ 1)
    (hr : ∀ c ∈ rs, c.Holds (areaVars V)) (hb : ∀ e ∈ known, e.Holds (areaVars V))
    (h : replay tb rs known steps = some out) : ∀ e ∈ out, e.Holds (areaVars V) := by
  induction steps generalizing known with
  | nil =>
    have he : known = out := by simpa [replay] using h
    rw [← he]
    exact hb
  | cons s ss ih =>
    simp only [replay] at h
    split_ifs at h with hs
    apply ih ?_ h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Step.sound ht hx hr hb hs
    · exact hb f hf

/-- The terminal pair of endpoint records gives a strict contradiction. -/
theorem false_of_endpoints {bound : List Endpoint} {x : ℕ → ℝ} {l u index : ℕ} {low high : ℚ}
    (h : ∀ e ∈ bound, e.Holds x)
    (hl : bound[l]? = some ⟨index,true,low⟩) (hu : bound[u]? = some ⟨index,false,high⟩)
    (hneg : high < low) : False := by
  have hlo : (low : ℝ) ≤ x index := h _ (List.mem_of_getElem? hl)
  have hhi : x index ≤ (high : ℝ) := h _ (List.mem_of_getElem? hu)
  exact (not_lt_of_ge (hlo.trans hhi)) (by exact_mod_cast hneg)

end Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
