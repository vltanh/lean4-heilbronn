module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePairTop.InitialSigns
public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.SignReplay
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Checked determinant, area-capacity and repeated-mesh deductions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

open Cover SignTrace IntervalCertificate
open LowerCentralThreeCaps (capacityPremise capacity_sound_of_bound)
open LowerCentralSidePair (signedPoly signedPoly_eval)
open TwoLowerBothSides (CapacityStep meshOK meshConflictOK)
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (MeshLabels meshFacts labelsOK_sound insideEither insideEither_sound clustered_false atLabels)

def cornerCapOK (t : Bracket) (sg : Bool) (cap : ℚ) : Bool :=
  let p := signedPoly t sg
  p.multiaffine && (endpoints boundsList.lower boundsList.upper p.support).all
    (fun w => decide (p.cornerValue w ≤ cap))

inductive Step
  | plucker (p : Plucker) (f : SFact)
  | capacity (c : CapacityStep) (sg : Bool) (cap : ℚ)
  | mesh (l : MeshLabels) (sg : Bool)

def Step.facts : Step → List SFact
  | .plucker _ f => [f]
  | .capacity c _ _ => [c.target]
  | .mesh l sg => meshFacts l sg

def Step.check (s : Step) (tb : List SFact) : Bool :=
  match s with
  | .plucker p f => p.infer tb == some f
  | .capacity c sg cap => cornerCapOK c.hull sg cap && capacityPremise tb c sg cap
  | .mesh l sg => meshOK tb l sg

def replay (tb : List SFact) : List Step → Option (List SFact)
  | [] => some tb
  | s::ss => if s.check tb then replay (s.facts++tb) ss else none

def conclusions (tb : List SFact) (ss : List Step) : List SFact :=
  ss.foldl (fun known s => s.facts++known) tb

def clusterOK (tb : List SFact) : Bool :=
  (LowerCentralSidePair.GeometricEnd.cluster 1 7 0 5 6 8).check tb

def meshEndOK (tb : List SFact) : Bool :=
  meshConflictOK tb (1,0,7,6,5,8) false

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem Core.corner_cap (S : Core h c d f Y Z P Q R) {t : Bracket} {sg : Bool} {cap : ℚ}
    (hc : cornerCapOK t sg cap = true) : sgArea sg (t.eval V) ≤ (cap : ℝ) := by
  simp only [cornerCapOK,Bool.and_eq_true] at hc
  rw [← signedPoly_eval]
  exact (signedPoly t sg).le_of_corners hc.1 _ _ _ _ (fun i _ => S.base_box i) hc.2

theorem Core.sign_step (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {s : Step} (hc : s.check tb = true) :
    AllHold (SFact.Holds V) s.facts := by
  cases s with
  | plucker p f =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact Plucker.infer_sound ht (beq_iff_eq.mp hc)
  | capacity c sg cap =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simp only [Step.check,Bool.and_eq_true] at hc
    exact capacity_sound_of_bound S.domain ht (S.corner_cap hc.1) hc.2
  | mesh l sg => exact S.domain.mesh_facts ht hc

theorem Core.replay (S : Core h c d f Y Z P Q R) {tb done : List SFact} {steps : List Step}
    (ht : AllHold (SFact.Holds V) tb) (hc : replay tb steps = some done) :
    AllHold (SFact.Holds V) done := by
  induction steps generalizing tb with
  | nil =>
    have he : tb = done := Option.some.inj hc
    exact he ▸ ht
  | cons s ss ih =>
    by_cases ok : s.check tb = true
    · exact ih ((S.sign_step ht ok).append ht) (by simpa [LowerCentralSidePairTop.replay,ok] using hc)
    · simp [LowerCentralSidePairTop.replay,ok] at hc

theorem Core.cluster_false (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) (hc : clusterOK tb = true) : False := by
  simp only [clusterOK,LowerCentralSidePair.GeometricEnd.check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hl,hr⟩,hp⟩,hq⟩,hp'⟩,hq'⟩ := hc
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
  have hm := S.domain.selection [1,7,0,5,6,8] (by decide) hLt hnd
  have he : atLabels V [1,7,0,5,6,8] = ![V 1,V 7,V 0,V 5,V 6,V 8] := by
    funext i; fin_cases i <;> rfl
  rw [he] at hm
  exact clustered_false
    (S.domain.square_physical 1) (S.domain.square_physical 7) (S.domain.square_physical 0)
    (insideEither_sound ht hr) (insideEither_sound ht hp) (insideEither_sound ht hq)
    (insideEither_sound ht hp') (insideEither_sound ht hq') hm

theorem Core.mesh_end_false (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) (hc : meshEndOK tb = true) : False := by
  simp only [meshEndOK,meshConflictOK,Bool.and_eq_true] at hc
  obtain ⟨f,hf,hn⟩ := List.any_eq_true.mp hc.2
  have hm := S.domain.mesh_facts ht hc.1 f hf
  have hg := lookup_sound ht (beq_iff_eq.mp hn)
  obtain ⟨u,b⟩ := f
  cases b <;> simp [SFact.Holds,OrientHolds] at hm hg <;> linarith

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePairTop
