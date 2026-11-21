module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Caps
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! The exact determinant, capacity, extremality, and interior-line rules. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (outsideOK OutsideReason onSide_sound weak_of_side some_strict
  LineTest orient_of_side opposite_orient GeometricEnd)
open LowerCentralThreeCaps (capacityPremise capacity_sound_of_bound)
open TwoLowerBothSides (CapacityStep edgeOutOK meshOK)
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (MeshLabels meshFacts labelsOK labelsOK_sound hasSign_sound hasSign areaTriangleOK triangleCost
  insideEither insideEither_sound clustered_false atLabels)
open TwoLowerCentralTwoTop (cornerCapOK pluckerConflict pluckerConflict_false)

inductive SignStep
  | box (t : Bracket) (sg : Bool) (cap : ℚ)
  | extreme (i j : ℕ) (sg : Bool) (v : CapacityStep)
  | capacity (v : CapacityStep) (sg : Bool) (cap : ℚ) (src : CapSource)
  | line (l : LineTest)
  | plucker (p : Plucker) (f : SFact)
  | mesh (l : MeshLabels) (sg : Bool)

def SignStep.facts : SignStep → List SFact
  | .box t sg _ => [t.fact sg]
  | .extreme _ _ _ v | .capacity v _ _ _ => [v.target]
  | .line l => [l.fact]
  | .plucker _ f => [f]
  | .mesh l sg => meshFacts l sg

def SignStep.check (s : SignStep) (b : Box) (tb : List SFact) : Bool :=
  match s with
  | .box t sg cap =>
    labelsOK [t.1,t.2.1,t.2.2] && cornerCapOK b t (!sg) cap && decide (cap < 93/1000)
  | .extreme i j sg v => outsideOK tb (.support i j sg) v
  | .capacity v sg cap src => src.check b v.hull sg cap && capacityPremise tb v sg cap
  | .line l => l.check tb
  | .plucker p f => p.infer tb == some f
  | .mesh l sg => meshOK tb l sg

def replaySigns (b : Box) (tb : List SFact) : List SignStep → Option (List SFact)
  | [] => some tb
  | s::ss => if s.check b tb then replaySigns b (s.facts++tb) ss else none

def conclusions (tb : List SFact) (ss : List SignStep) : List SFact :=
  ss.foldl (fun known s => s.facts++known) tb

def triangleConflict (b : Box) (tb : List SFact) (t : Bracket) (sg : Bool) (ps : List ℕ)
    (cap : ℚ) (src : CapSource) : Bool :=
  src.check b t sg cap && areaTriangleOK tb t sg ps && decide (cap < triangleCost ps.length)

def clusterOK (tb : List SFact) (a b c r p q : ℕ) : Bool :=
  (GeometricEnd.cluster a b c r p q).check tb

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

private theorem inTriangle_of_edges {A B C X : Point} {sg : Bool}
    (ha : OrientHolds sg (sarea A B X)) (hb : OrientHolds sg (sarea B C X))
    (hc : OrientHolds sg (sarea C A X)) : InsideTriangle X A B C := by
  cases sg
  · right
    refine ⟨?_,?_,?_⟩
    · rw [sarea_swap₁₂ C A,neg_pos]
      exact hc
    · rw [sarea_swap₁₂ B C,neg_pos]
      exact hb
    · rw [sarea_swap₁₂ A B,neg_pos]
      exact ha
  · exact Or.inl ⟨ha,hb,hc⟩

theorem support_outside {tb : List SFact}
  (ht : AllHold (SFact.Holds V) tb) {a b c p : ℕ} {i j : ℕ} {sg : Bool}
  (hl : labelsOK [p,a,b,c] = true) (hc : (OutsideReason.support i j sg).premise tb (a,b,c) p = true)
  (hin : InsideTriangle (V p) (V a) (V b) (V c)) : False := by
  simp only [OutsideReason.premise,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true] at hc
  have hx (ta tb tc : ℕ) (hX : InTriangle (V p) (V ta) (V tb) (V tc))
      (hs : ∀ v ∈ [ta,tb,tc], v ∈ [a,b,c]) (hn : [ta,tb,tc].Nodup) : False := by
    have hA := onSide_sound ht (hc.2 ta (hs _ (by simp)))
    have hB := onSide_sound ht (hc.2 tb (hs _ (by simp)))
    have hC := onSide_sound ht (hc.2 tc (hs _ (by simp)))
    have hoff : 0 < sgArea sg (sarea (V i) (V j) (V ta)) ∨
        0 < sgArea sg (sarea (V i) (V j) (V tb)) ∨
        0 < sgArea sg (sarea (V i) (V j) (V tc)) := by
      exact some_strict hn hA hB hC
    have h := interpolate hX (weak_of_side hA) (weak_of_side hB) (weak_of_side hC) hoff
    rcases hc.1 with e | e
    · rw [e,sarea_self₁₃] at h
      cases sg <;> simpa [OrientHolds] using h
    · rw [e,sarea_self₂₃] at h
      cases sg <;> simpa [OrientHolds] using h
  have hn := (labelsOK_sound hl).2.of_cons
  rcases hin with h | h
  · exact hx a b c h (fun v hv => hv) hn
  · exact hx a c b h (fun v hv => by
      simp [List.mem_cons] at hv ⊢
      tauto)
      ((List.Perm.cons a (List.Perm.swap ..)).nodup_iff.mp hn)

theorem Core.extreme_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {i j : ℕ} {sg : Bool} {v : CapacityStep}
    (hc : outsideOK tb (.support i j sg) v = true) : SFact.Holds V v.target := by
  rcases v with ⟨⟨a,b,c⟩,ps,p,target⟩
  simp only [outsideOK,Bool.and_eq_true,Bool.or_eq_true] at hc
  obtain ⟨⟨hl,hr⟩,hedges⟩ := hc
  have no_fit := support_outside ht hl hr
  obtain ⟨hv,hn⟩ := labelsOK_sound hl
  have test (i j : ℕ) (hi : i ∈ [a,b,c]) (hj : j ∈ [a,b,c]) (hij : i ≠ j)
      (sg : Bool) (h : OrientHolds sg (sarea (V i) (V j) (V p)) → False) :
      OrientHolds (!sg) (sarea (V i) (V j) (V p)) := by
    have ni (k : ℕ) (hk : k ∈ [a,b,c]) : k ≠ p := fun e => (List.nodup_cons.mp hn).1 (e ▸ hk)
    have nz := S.domain.nonzero (hv i (List.mem_cons_of_mem _ hi)) (hv j (List.mem_cons_of_mem _ hj))
      (hv p (by simp)) hij (ni j hj) (ni i hi)
    exact orient_of_side (opposite_orient nz h)
  have abc := hn.of_cons
  simp [List.nodup_cons] at abc
  have finish (sg : Bool) (hh : edgeOutOK tb ⟨(a,b,c),ps,p,target⟩ sg = true) :
      SFact.Holds V target := by
    simp only [edgeOutOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
    rcases hh with (⟨⟨rfl,hb⟩,hc⟩ | ⟨⟨rfl,hc⟩,ha⟩) | ⟨⟨rfl,ha⟩,hb⟩
    · exact Bracket.fact_intro (a,b,p) (!sg) (test a b (by simp) (by simp) abc.1.1 sg
        (fun ha => no_fit (inTriangle_of_edges ha (hasSign_sound ht hb) (hasSign_sound ht hc))))
    · exact Bracket.fact_intro (b,c,p) (!sg) (test b c (by simp) (by simp) abc.2 sg
        (fun hb => no_fit (inTriangle_of_edges (hasSign_sound ht ha) hb (hasSign_sound ht hc))))
    · exact Bracket.fact_intro (c,a,p) (!sg) (test c a (by simp) (by simp) (Ne.symm abc.1.2) sg
        (fun hc => no_fit (inTriangle_of_edges (hasSign_sound ht ha) (hasSign_sound ht hb) hc)))
  exact hedges.elim (fun h => finish true h.2) (fun h => finish false h.2)


theorem Core.box_sign (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x) {t : Bracket} {sg : Bool} {cap : ℚ}
    (hl : labelsOK [t.1,t.2.1,t.2.2] = true) (hc : cornerCapOK b t (!sg) cap = true)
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
  have hcap₀ := S.corner_cap hb hc
  have hn : Bracket.eval V (a,b,c) ≠ 0 := by
    change sarea (V a) (V b) (V c) ≠ 0
    exact S.domain.nonzero (hLt a (by simp)) (hLt b (by simp)) (hLt c (by simp)) hnd.1.1 hnd.2 hnd.1.2
  apply Bracket.fact_intro (a,b,c) sg
  by_contra hn'
  have hv := orient_of_side (opposite_orient hn hn')
  rw [sgArea_eq_abs hv] at hcap₀
  exact (not_lt_of_ge (hm.trans hcap₀)) hcap'


theorem Core.sign_step (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {s : SignStep} (hc : s.check b tb = true) :
    AllHold (SFact.Holds V) s.facts := by
  cases s with
  | box t sg cap =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simp only [SignStep.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact S.box_sign hb hc.1.1 hc.1.2 hc.2
  | extreme i j sg v =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact S.extreme_sound ht hc
  | capacity v sg cap src =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simp only [SignStep.check,Bool.and_eq_true] at hc
    exact capacity_sound_of_bound S.domain ht (S.area_cap hb hc.1) hc.2
  | line l =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact l.sound S.domain ht hc
  | plucker p f =>
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact Plucker.infer_sound ht (beq_iff_eq.mp hc)
  | mesh l sg => exact S.domain.mesh_facts ht hc

theorem Core.replay_signs (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x)
    {tb done : List SFact} {steps : List SignStep}
    (ht : AllHold (SFact.Holds V) tb) (hc : replaySigns b tb steps = some done) :
    AllHold (SFact.Holds V) done := by
  induction steps generalizing tb with
  | nil => exact (Option.some.inj hc) ▸ ht
  | cons s ss ih =>
    by_cases h : s.check b tb = true
    · exact ih ((S.sign_step hb ht h).append ht) (by simpa [replaySigns,h] using hc)
    · simp [replaySigns,h] at hc

theorem Core.triangle_conflict (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {t : Bracket} {sg : Bool}
    {ps : List ℕ} {cap : ℚ} {src : CapSource}
    (hc : triangleConflict b tb t sg ps cap src = true) : False := by
  simp only [triangleConflict,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact (not_lt_of_ge ((S.domain.triangle_checked ht hc.1.2).trans (S.area_cap hb hc.1.1)))
    (by exact_mod_cast hc.2)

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

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
