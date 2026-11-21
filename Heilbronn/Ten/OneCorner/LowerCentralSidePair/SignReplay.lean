module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.InitialSigns
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Outside
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Mesh

/-! Replay the signs and direct geometric contradictions in the right-pair case tree. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerBothSides (CapacityStep meshOK)
open Pentagon (MeshLabels meshFacts labelsOK labelsOK_sound areaTriangleOK triangleCost
  insideEither insideEither_sound clustered_false)
open Cover SignTrace

inductive SignStep
  | box (t : Bracket) (sg : Bool) (cap : ℚ)
  | outside (r : OutsideReason) (v : CapacityStep)
  | line (l : LineTest)
  | plucker (p : Plucker) (f : SFact)
  | mesh (l : MeshLabels) (sg : Bool)

def SignStep.step (s : SignStep) (tb : List SFact) : Option (List SFact) :=
  match s with
  | .box t sg cap =>
    if labelsOK [t.1,t.2.1,t.2.2] && cornerCapOK t (!sg) cap && decide (cap < 93/1000)
    then some [t.fact sg] else none
  | .outside r v => if outsideOK tb r v then some [v.target] else none
  | .line l => if l.check tb then some [l.fact] else none
  | .plucker p f => if p.infer tb == some f then some [f] else none
  | .mesh l sg => if meshOK tb l sg then some (meshFacts l sg) else none

def replaySigns (tb : List SFact) : List SignStep → Option (List SFact)
  | [] => some tb
  | s::ss => do
    let fs ← s.step tb
    replaySigns (fs ++ tb) ss

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.box_sign (S : Core h c d f Y Z P Q R) {t : Bracket} {sg : Bool} {cap : ℚ}
    (hl : labelsOK [t.1,t.2.1,t.2.2] = true) (hc : cornerCapOK t (!sg) cap = true)
    (hcap : cap < 93/1000) : SFact.Holds V (t.fact sg) := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
  simp [List.nodup_cons] at hnd
  have hm := S.domain.abs_clearance (hLt a (by simp)) (hLt b (by simp)) (hLt c (by simp))
    hnd.1.1 hnd.2 hnd.1.2
  have hcap' : (cap : ℝ) < 93/1000 := by
    have hr : (cap : ℝ) < ((93/1000 : ℚ) : ℝ) := Rat.cast_lt.mpr hcap
    norm_num at hr
    exact hr
  have hb := S.corner_cap hc
  have hn : Bracket.eval V (a,b,c) ≠ 0 := by
    change sarea (V a) (V b) (V c) ≠ 0
    exact S.domain.nonzero (hLt a (by simp)) (hLt b (by simp)) (hLt c (by simp)) hnd.1.1 hnd.2 hnd.1.2
  apply Bracket.fact_intro (a,b,c) sg
  by_contra hn'
  have hv := orient_of_side (opposite_orient hn hn')
  rw [sgArea_eq_abs hv] at hb
  exact (not_lt_of_ge (hm.trans hb)) hcap'

private theorem Core.step_sound (S : Core h c d f Y Z P Q R) {tb fs : List SFact} {s : SignStep}
    (ht : AllHold (SFact.Holds V) tb) (hc : s.step tb = some fs) :
    AllHold (SFact.Holds V) fs := by
  cases s with
  | box t sg cap =>
    simp only [SignStep.step,Option.ite_none_right_eq_some,Option.some.injEq,
      Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨hc,rfl⟩ := hc
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact S.box_sign hc.1.1 hc.1.2 hc.2
  | outside r v =>
    simp only [SignStep.step,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨hc,rfl⟩ := hc
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact S.outside_sound ht hc
  | line l =>
    simp only [SignStep.step,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨hc,rfl⟩ := hc
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact l.sound S.domain ht hc
  | plucker p f =>
    simp only [SignStep.step,Option.ite_none_right_eq_some,Option.some.injEq,beq_iff_eq] at hc
    obtain ⟨hc,rfl⟩ := hc
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact p.infer_sound ht hc
  | mesh l sg =>
    simp only [SignStep.step,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨hc,rfl⟩ := hc
    exact S.domain.mesh_facts ht hc

theorem Core.replay_signs (S : Core h c d f Y Z P Q R) {tb done : List SFact} {steps : List SignStep}
    (ht : AllHold (SFact.Holds V) tb) (hc : replaySigns tb steps = some done) :
    AllHold (SFact.Holds V) done := by
  induction steps generalizing tb with
  | nil =>
    change some tb = some done at hc
    obtain rfl := Option.some.inj hc
    exact ht
  | cons s ss ih =>
    unfold replaySigns at hc
    cases h : s.step tb with
    | none => simp [h] at hc
    | some fs =>
      simp only [h] at hc
      exact ih ((S.step_sound ht h).append ht) hc

end

inductive GeometricEnd
  | cluster (a b c r p q : ℕ)
  | cap (t : Bracket) (ps : List ℕ) (sg : Bool) (cap : ℚ) (src : CapSource)
  | plucker (p : Plucker) (sg : Bool)

def GeometricEnd.check (tb : List SFact) : GeometricEnd → Bool
  | .cluster a b c r p q =>
    labelsOK [a,b,c,r,p,q] && insideEither tb (a,b,c) r && insideEither tb (a,b,c) p &&
      insideEither tb (a,b,c) q && insideEither tb (a,b,r) p && insideEither tb (a,b,r) q
  | .cap t ps sg value src => areaTriangleOK tb t sg ps && src.check t sg value && decide (value < triangleCost ps.length)
  | .plucker p sg => p.first.read tb == some sg && p.second.read tb == some sg && p.third.read tb == some sg

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.geometric_false (S : Core h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {g : GeometricEnd} (hg : g.check tb = true) : False := by
  cases g with
  | cluster a b c r p q =>
    simp only [GeometricEnd.check,Bool.and_eq_true] at hg
    obtain ⟨⟨⟨⟨⟨hl,hr⟩,hp⟩,hq⟩,hp'⟩,hq'⟩ := hg
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    have hm := S.domain.selection [a,b,c,r,p,q] (by simp) hLt hnd
    have hEq : Pentagon.atLabels V [a,b,c,r,p,q] = ![V a,V b,V c,V r,V p,V q] := by
      funext i; fin_cases i <;> rfl
    rw [hEq] at hm
    have hsq : ∀ j ∈ [a,b,c,r,p,q], V j ∈ unitSquare := fun j hj => S.square_physical ⟨j,hLt j hj⟩
    exact clustered_false (hsq a (by simp)) (hsq b (by simp)) (hsq c (by simp))
      (insideEither_sound ht hr) (insideEither_sound ht hp) (insideEither_sound ht hq)
      (insideEither_sound ht hp') (insideEither_sound ht hq') hm
  | cap t ps sg cap src =>
    simp only [GeometricEnd.check,Bool.and_eq_true,decide_eq_true_eq] at hg
    exact (not_lt_of_ge ((S.domain.triangle_checked ht hg.1.1).trans (S.area_cap hg.1.2)))
      (by exact_mod_cast hg.2)
  | plucker p sg =>
    simp only [GeometricEnd.check,Bool.and_eq_true,beq_iff_eq] at hg
    have h₁ := Product.read_sound ht hg.1.1
    have h₂ := Product.read_sound ht hg.1.2
    have h₃ := Product.read_sound ht hg.2
    have hh := p.relation V
    cases sg <;> simp [OrientHolds] at h₁ h₂ h₃ <;> linarith only [h₁,h₂,h₃,hh]

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
