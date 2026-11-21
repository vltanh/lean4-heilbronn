module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.InitialSigns
public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.SignReplay
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay
public import Heilbronn.Ten.SignTrace.Interpolation

/-! Checked determinant, area-capacity and repeated-mesh deductions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace IntervalCertificate
open LowerCentralThreeCaps (capacityPremise capacity_sound_of_bound)
open LowerCentralSidePair (signedPoly signedPoly_eval)
open TwoLowerBothSides (CapacityStep meshOK)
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
  | interpolate (r : Interpolation)

def Step.facts : Step → List SFact
  | .plucker _ f => [f]
  | .capacity c _ _ => [c.target]
  | .mesh l sg => meshFacts l sg
  | .interpolate r => [r.fact]

def Step.check (s : Step) (tb : List SFact) : Bool :=
  match s with
  | .plucker p f => p.infer tb == some f
  | .capacity c sg cap => cornerCapOK c.hull sg cap && capacityPremise tb c sg cap
  | .mesh l sg => meshOK tb l sg
  | .interpolate r => r.check tb

def replay (tb : List SFact) : List Step → Option (List SFact)
  | [] => some tb
  | s::ss => if s.check tb then replay (s.facts++tb) ss else none

def conclusions (tb : List SFact) (ss : List Step) : List SFact :=
  ss.foldl (fun known s => s.facts++known) tb

def clusterOK (tb : List SFact) (a b c r p q : ℕ) : Bool :=
  (LowerCentralSidePair.GeometricEnd.cluster a b c r p q).check tb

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
  | interpolate r =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact Interpolation.sound ht hc

theorem Core.replay (S : Core h c d f Y Z P Q R) {tb done : List SFact} {steps : List Step}
    (ht : AllHold (SFact.Holds V) tb) (hc : replay tb steps = some done) :
    AllHold (SFact.Holds V) done := by
  induction steps generalizing tb with
  | nil =>
    have he : tb = done := Option.some.inj hc
    exact he ▸ ht
  | cons s ss ih =>
    by_cases ok : s.check tb = true
    · exact ih ((S.sign_step ht ok).append ht) (by simpa [TwoLowerThreeTop.replay,ok] using hc)
    · simp [TwoLowerThreeTop.replay,ok] at hc

theorem Core.cluster_false (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {a b c r p q : ℕ} (hc : clusterOK tb a b c r p q = true) : False := by
  simp only [clusterOK,LowerCentralSidePair.GeometricEnd.check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hl,hr⟩,hp⟩,hq⟩,hp'⟩,hq'⟩ := hc
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
  have hm := S.domain.selection [a,b,c,r,p,q] (by simp) hLt hnd
  have he : atLabels V [a,b,c,r,p,q] = ![V a,V b,V c,V r,V p,V q] := by
    funext i; fin_cases i <;> rfl
  rw [he] at hm
  have hsq : ∀ j ∈ [a,b,c,r,p,q], V j ∈ unitSquare :=
    fun j hj => S.domain.square_physical ⟨j,hLt j hj⟩
  exact clustered_false (hsq a (by simp)) (hsq b (by simp)) (hsq c (by simp))
    (insideEither_sound ht hr) (insideEither_sound ht hp) (insideEither_sound ht hq)
    (insideEither_sound ht hp') (insideEither_sound ht hq') hm

end

end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
