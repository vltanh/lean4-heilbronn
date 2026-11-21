module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.AreaCaps
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignConclusions

/-! Actual orientation deductions in the central-pair and three-cap case. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerBothSides (CapacityStep edgeOutOK meshOK)
open LowerCentralSidePair (OutsideReason SignStep Hull onSide onSide_sound some_strict
  weak_of_side orient_of_side opposite_orient signConclusions)
open Pentagon (labelsOK labelsOK_sound hasSign hasSign_sound insideEither insideEither_sound
  areaTriangleOK triangleCost meshFacts)
open SignTrace Cover

/-- A capacity test verifies its occupants before considering the candidate. -/
def outsidePremise (r : OutsideReason) (tb : List SFact) (t : Bracket) (p : ℕ) : Bool :=
  let (a,b,c) := t
  match r with
  | .support i j sg =>
    (p == i || p == j) && [a,b,c].all (onSide tb i j sg)
  | .capacity inside sg cap src =>
    labelsOK (a::b::c::p::inside) && decide (inside.length < 3) &&
      hasSign tb t sg && inside.all (insideEither tb t) &&
      capCheck src t sg cap && decide (cap < triangleCost (inside.length+1))
  | .four inside =>
    labelsOK (a::b::c::p::inside) && decide (inside.length = 3) && inside.all (insideEither tb t)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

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

theorem Core.outside (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {a b c p : ℕ} {r : OutsideReason}
    (hl : labelsOK [p,a,b,c] = true) (hc : outsidePremise r tb (a,b,c) p = true)
    (hin : InsideTriangle (V p) (V a) (V b) (V c)) : False := by
  cases r with
  | support i j sg =>
    simp only [outsidePremise,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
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
  | capacity inside sg cap src =>
    simp only [outsidePremise,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hl,hn⟩,hsg⟩,hI⟩,hs⟩,hc⟩ := hc
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    have hcost := S.domain.triangle_cost (ps := p::inside) (by simp; omega) hLt hnd
      (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hin
        · exact insideEither_sound ht (hI _ hr))
    have hcap := S.area_cap hs
    rw [sgArea_eq_abs (hasSign_sound ht hsg)] at hcap
    have hcontra : (cap : ℝ) < (triangleCost (inside.length+1) : ℝ) := by exact_mod_cast hc
    exact (not_lt_of_ge (hcost.trans hcap)) hcontra
  | four inside =>
    simp only [outsidePremise,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    obtain ⟨⟨hl,hn⟩,hc⟩ := hc
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    exact S.domain.no_four hn hLt hnd hin (fun r hr => insideEither_sound ht (hc _ hr))

def outsideOK (tb : List SFact) (r : OutsideReason) (v : CapacityStep) : Bool :=
  let (a,b,c) := v.hull
  labelsOK [v.candidate,a,b,c] && outsidePremise r tb v.hull v.candidate &&
    ((hasSign tb v.hull true && edgeOutOK tb v true) ||
    (hasSign tb v.hull false && edgeOutOK tb v false))

theorem Core.outside_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {r : OutsideReason} {v : CapacityStep}
    (hc : outsideOK tb r v = true) : SFact.Holds V v.target := by
  rcases v with ⟨⟨a,b,c⟩,ps,p,target⟩
  simp only [outsideOK,Bool.and_eq_true,Bool.or_eq_true] at hc
  obtain ⟨⟨hl,hr⟩,hedges⟩ := hc
  have no_fit := S.outside ht hl hr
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


end

def signStep (s : SignStep) (tb : List SFact) : Option (List SFact) :=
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
    let fs ← signStep s tb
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
    (ht : AllHold (SFact.Holds V) tb) (hc : signStep s tb = some fs) :
    AllHold (SFact.Holds V) fs := by
  cases s with
  | box t sg cap =>
    simp only [signStep,Option.ite_none_right_eq_some,Option.some.injEq,
      Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨hc,rfl⟩ := hc
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact S.box_sign hc.1.1 hc.1.2 hc.2
  | outside r v =>
    simp only [signStep,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨hc,rfl⟩ := hc
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact S.outside_sound ht hc
  | line l =>
    simp only [signStep,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨hc,rfl⟩ := hc
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact l.sound S.domain ht hc
  | plucker p f =>
    simp only [signStep,Option.ite_none_right_eq_some,Option.some.injEq,beq_iff_eq] at hc
    obtain ⟨hc,rfl⟩ := hc
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact p.infer_sound ht hc
  | mesh l sg =>
    simp only [signStep,Option.ite_none_right_eq_some,Option.some.injEq] at hc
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
    cases h : signStep s tb with
    | none => simp [h] at hc
    | some fs =>
      simp only [h] at hc
      exact ih ((S.step_sound ht h).append ht) hc

end

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
