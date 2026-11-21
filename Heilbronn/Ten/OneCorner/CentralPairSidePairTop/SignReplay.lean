module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.UpperCaps
public import Heilbronn.Ten.OneCorner.Pentagon.GeometricLeaves

/-! The Plücker and occupied-triangle sign deductions and the geometric leaves. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace
open Pentagon (hasSign hasSign_sound labelsOK labelsOK_sound areaTriangleOK triangleInside_sound insideEither_sound triangleCost
  clusteredOrder geometricOK clustered_false atLabels)

structure CapacityStep where
  cap : AreaCap
  occupant : ℕ
  candidate : ℕ
  target : SFact

def CapacityStep.edgeOK (c : CapacityStep) (tb : List SFact) : Bool :=
  let (a,b,d) := c.cap.triple
  let r := c.candidate
  let sg := c.cap.positive
  ((c.target == Bracket.fact (a,b,r) (!sg)) && hasSign tb (b,d,r) sg && hasSign tb (d,a,r) sg) ||
  ((c.target == Bracket.fact (b,d,r) (!sg)) && hasSign tb (d,a,r) sg && hasSign tb (a,b,r) sg) ||
  ((c.target == Bracket.fact (d,a,r) (!sg)) && hasSign tb (a,b,r) sg && hasSign tb (b,d,r) sg)

def CapacityStep.check (c : CapacityStep) (tb : List SFact) : Bool :=
  let (a,b,d) := c.cap.triple
  labelsOK [a,b,d,c.candidate,c.occupant] &&
    c.cap.check && decide (c.cap.upper < triangleCost 2) &&
    areaTriangleOK tb c.cap.triple c.cap.positive [c.occupant] && c.edgeOK tb

def pluckerBad (tb : List SFact) (p : Plucker) : Bool :=
  [p.first,p.second,p.third].all (fun t => t.read tb == some true) ||
    [p.first,p.second,p.third].all (fun t => t.read tb == some false)

theorem pluckerBad_sound {V : ℕ → Point} {tb : List SFact} {p : Plucker}
    (ht : AllHold (SFact.Holds V) tb) (hc : pluckerBad tb p = true) : False := by
  simp only [pluckerBad,Bool.or_eq_true,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with ⟨a,b,c⟩ | ⟨a,b,c⟩
  all_goals
    have ha := Product.read_sound ht a
    have hb := Product.read_sound ht b
    have hc := Product.read_sound ht c
    simp [OrientHolds] at ha hb hc
    linarith only [p.relation V,ha,hb,hc]

private theorem inside_of_edges {A B C R : Point} {sg : Bool}
    (ha : OrientHolds sg (sarea A B R)) (hb : OrientHolds sg (sarea B C R))
    (hc : OrientHolds sg (sarea C A R)) : InsideTriangle R A B C := by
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

private theorem other_sign {v : ℝ} (hn : v ≠ 0) {sg : Bool}
    (hc : OrientHolds sg v → False) : OrientHolds (!sg) v := by
  rcases lt_or_gt_of_ne hn with h | h <;> cases sg
  · exact (hc h).elim
  · exact h
  · exact h
  · exact (hc h).elim

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => TwoLowerSideTop.physicalPoint (TwoLowerSideTop.coordinates h c d f Y Z P Q R)

theorem Core.capacity_sound (S : Core h c d f Y Z P Q R) {tb : List SFact} {step : CapacityStep}
    (ht : AllHold (SFact.Holds V) tb) (hc : step.check tb = true) : SFact.Holds V step.target := by
  rcases step with ⟨⟨⟨a,b,d⟩,sg,cap,poly,seq⟩,p,r,goal⟩
  simp only [CapacityStep.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨labels,hCap⟩,hcost⟩,hInner⟩,hEdge⟩ := hc
  have bound := areaCap_sound S hCap
  obtain ⟨hl,hn⟩ := labelsOK_sound labels
  have known : InsideTriangle (V p) (V a) (V b) (V d) := by
    have h := hInner
    simp only [areaTriangleOK,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true] at h
    exact triangleInside_sound ht h.2
  have orientation : OrientHolds sg (Bracket.eval V (a,b,d)) := by
    have h := hInner
    simp only [areaTriangleOK,Bool.and_eq_true,List.all_cons,List.all_nil,Bool.and_true] at h
    exact hasSign_sound ht h.1.2
  have too_many (hr : InsideTriangle (V r) (V a) (V b) (V d)) : False := by
    have t := S.domain.triangle_cost (a := a) (b := b) (c := d) (ps := [r,p]) (by simp) hl hn (by
      intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl
      · exact hr
      · exact known)
    change (triangleCost 2 : ℝ) ≤ |Bracket.eval V (a,b,d)| at t
    rw [← sgArea_eq_abs orientation] at t
    have bad : (cap : ℝ) < (triangleCost 2 : ℝ) := by exact_mod_cast hcost
    exact (t.trans bound).not_gt bad
  have nz (i j : ℕ) (hi : i ∈ [a,b,d]) (hj : j ∈ [a,b,d]) (hn' : i ≠ j) : sarea (V i) (V j) (V r) ≠ 0 := by
    have e : ∀ i ∈ [a,b,d], i ≠ r := by
      simp [List.nodup_cons] at hn
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl <;> tauto
    have hbnd (i : ℕ) (hi : i ∈ [a,b,d]) : i < 10 := by
      apply hl i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      tauto
    exact S.domain.nonzero (hbnd i hi) (hbnd j hj) (hl r (by simp)) hn' (e j hj) (e i hi)
  have distinct : a ≠ b ∧ b ≠ d ∧ d ≠ a := by
    simp [List.nodup_cons] at hn
    exact ⟨hn.1.1,hn.2.1.1,Ne.symm hn.1.2.1⟩
  simp only [CapacityStep.edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hEdge
  rcases hEdge with (⟨⟨rfl,hb⟩,hd⟩ | ⟨⟨rfl,hd⟩,ha⟩) | ⟨⟨rfl,ha⟩,hb⟩
  · exact Bracket.fact_intro (a,b,r) (!sg) (other_sign (nz a b (by simp) (by simp) distinct.1)
      (fun ha => too_many (inside_of_edges ha (hasSign_sound ht hb) (hasSign_sound ht hd))))
  · exact Bracket.fact_intro (b,d,r) (!sg) (other_sign (nz b d (by simp) (by simp) distinct.2.1)
      (fun hb => too_many (inside_of_edges (hasSign_sound ht ha) hb (hasSign_sound ht hd))))
  · exact Bracket.fact_intro (d,a,r) (!sg) (other_sign (nz d a (by simp) (by simp) distinct.2.2)
      (fun hd => too_many (inside_of_edges (hasSign_sound ht ha) (hasSign_sound ht hb) hd)))

end

inductive Step
  | plucker (p : Plucker) (target : SFact)
  | capacity (c : CapacityStep)

def Step.target : Step → SFact
  | .plucker _ t => t
  | .capacity c => c.target

def Step.check (tb : List SFact) : Step → Bool
  | .plucker p t => p.infer tb == some t
  | .capacity c => c.check tb

def replaySigns (tb : List SFact) : List Step → Option (List SFact)
  | [] => some tb
  | step::ss => if step.check tb then replaySigns (step.target::tb) ss else none

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => TwoLowerSideTop.physicalPoint (TwoLowerSideTop.coordinates h c d f Y Z P Q R)

theorem Core.replay_signs (S : Core h c d f Y Z P Q R) {tb out : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {steps : List Step} (hc : replaySigns tb steps = some out) :
    AllHold (SFact.Holds V) out := by
  induction steps generalizing tb with
  | nil => exact (Option.some.inj hc) ▸ ht
  | cons s ss ih =>
    simp only [replaySigns] at hc
    split_ifs at hc with he
    apply ih ?_ hc
    intro t ht'
    rcases List.mem_cons.mp ht' with rfl | hn
    · cases s
      · exact Plucker.infer_sound ht (beq_iff_eq.mp he)
      · exact S.capacity_sound ht he
    · exact ht t hn

end

inductive Geometry
  | plucker (p : Plucker)
  | cap (rule : AreaCap) (inside : List ℕ)
  | cluster (hull : Bracket) (pivot : ℕ) (sector : Bracket) (p q : ℕ)

def Geometry.check (tb : List SFact) : Geometry → Bool
  | .plucker p => pluckerBad tb p
  | .cap rule xs => rule.check && decide (rule.upper < triangleCost xs.length) &&
    areaTriangleOK tb rule.triple rule.positive xs
  | .cluster hull r sector p q => geometricOK tb (.clustered hull r sector (p,q))

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => TwoLowerSideTop.physicalPoint (TwoLowerSideTop.coordinates h c d f Y Z P Q R)

theorem Core.geometry_false (S : Core h c d f Y Z P Q R) {tb : List SFact} {g : Geometry}
    (ht : AllHold (SFact.Holds V) tb) (hc : g.check tb = true) : False := by
  cases g with
  | plucker p => exact pluckerBad_sound ht hc
  | cap rule ps =>
    simp only [Geometry.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have lo := S.domain.triangle_checked ht hc.2
    have up := areaCap_sound S hc.1.1
    have gap : (rule.upper : ℝ) < (triangleCost ps.length : ℝ) := by exact_mod_cast hc.1.2
    exact (lo.trans up).not_gt gap
  | cluster hull r sector p q =>
    rcases hpre : clusteredOrder hull sector with ⟨a,b,c⟩
    simp only [Geometry.check,geometricOK,hpre,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hl,he⟩,hr⟩,hp⟩,hq⟩,hp'⟩,hq'⟩ := hc
    subst sector
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    have hm := S.domain.selection [a,b,c,r,p,q] (by simp) hLt hnd
    have hEq : atLabels V [a,b,c,r,p,q] = ![V a,V b,V c,V r,V p,V q] := by
      funext i; fin_cases i <;> rfl
    rw [hEq] at hm
    have hsq : ∀ j ∈ [a,b,c,r,p,q], V j ∈ unitSquare := fun j hj => S.domain.square_physical ⟨j,hLt j hj⟩
    exact clustered_false (hsq a (by simp)) (hsq b (by simp)) (hsq c (by simp))
      (insideEither_sound ht hr) (insideEither_sound ht hp) (insideEither_sound ht hq)
      (insideEither_sound ht hp') (insideEither_sound ht hq') hm

end

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
