module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.InitialSigns
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarAreas
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Capacity
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Outside

/-! Replay the determinant deductions, including the two static triangle caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerBothSides (CapacityStep edgeOutOK)
open LowerCentralSidePair (orient_of_side opposite_orient signedPoly signedPoly_eval)
open Pentagon (labelsOK labelsOK_sound hasSign hasSign_sound insideEither insideEither_sound
  triangleCost)
open SignTrace Cover IntervalCertificate

def cornerCapOK (t : Bracket) (sg : Bool) (cap : ℚ) : Bool :=
  let p := signedPoly t sg
  p.multiaffine && (endpoints (fun i => (bounds i).1) (fun i => (bounds i).2) p.support).all
    (fun w => decide (p.cornerValue w ≤ cap))

def capacityPremise (tb : List SFact) (v : CapacityStep) (sg : Bool) (cap : ℚ) : Bool :=
  let (a,b,c) := v.hull
  labelsOK (a::b::c::v.candidate::v.inside) &&
    decide (v.inside.length ≤ 3) && hasSign tb v.hull sg && v.inside.all (insideEither tb v.hull) &&
    (decide (v.inside.length = 3) || decide (cap < triangleCost (v.inside.length+1))) && edgeOutOK tb v sg

def capacityOK (tb : List SFact) (v : CapacityStep) (sg : Bool) (cap : ℚ) : Bool :=
  cornerCapOK v.hull sg cap && capacityPremise tb v sg cap

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem Core.corner_cap (S : Core h c d f Y Z P Q R) {t : Bracket} {sg : Bool} {cap : ℚ}
    (hc : cornerCapOK t sg cap = true) : sgArea sg (t.eval V) ≤ (cap : ℝ) := by
  simp only [cornerCapOK,Bool.and_eq_true] at hc
  rw [← signedPoly_eval]
  exact (signedPoly t sg).le_of_corners hc.1 _ _ _ _ (fun i _ => S.base_box i) hc.2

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
end

/-- The triangle capacity inference needs just its certified signed-area cap
and the actual-configuration minimum for the participating labels. -/
theorem capacity_sound_of_bound {V : ℕ → Point} (D : LowerCentralSidePair.Domain V)
    {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {v : CapacityStep} {sg : Bool} {cap : ℚ}
    (hu : sgArea sg (v.hull.eval V) ≤ (cap : ℝ))
    (hc : capacityPremise tb v sg cap = true) : SFact.Holds V v.target := by
  rcases v with ⟨⟨a,b,c⟩,ps,p,target⟩
  simp only [capacityPremise,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hl,hn⟩,hsg⟩,hI⟩,hlt⟩,hedges⟩ := hc
  obtain ⟨hv,hnd⟩ := labelsOK_sound hl
  have no_fit (hin : InsideTriangle (V p) (V a) (V b) (V c)) : False := by
    rcases hlt with heleven | hlt
    · exact D.no_four heleven hv hnd hin (fun r hr => insideEither_sound ht (hI _ hr))
    by_cases hp : ps.length = 3
    · exact D.no_four hp hv hnd hin (fun r hr => insideEither_sound ht (hI _ hr))
    · have hcost := D.triangle_cost (ps := p::ps) (by simp; omega) hv hnd
        (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hin
          · exact insideEither_sound ht (hI _ hr))
      have hu := (sgArea_eq_abs (hasSign_sound ht hsg)) ▸ hu
      have hs : (cap : ℝ) < (triangleCost (ps.length+1) : ℝ) := by exact_mod_cast hlt
      exact (not_lt_of_ge (hcost.trans hu)) hs
  have hn : a ≠ b ∧ a ≠ c ∧ a ≠ p ∧ b ≠ c ∧ b ≠ p ∧ c ≠ p := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at hnd
    tauto
  have test (i j : ℕ) (hi : i ∈ [a,b,c]) (hj : j ∈ [a,b,c]) (hij : i ≠ j)
      (sg : Bool) (h : OrientHolds sg (sarea (V i) (V j) (V p)) → False) :
      OrientHolds (!sg) (sarea (V i) (V j) (V p)) := by
    have hv₀ : ∀ u ∈ [a,b,c], u < 10 := by
      intro u hu
      apply hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu ⊢
      tauto
    have ni (k : ℕ) (hk : k ∈ [a,b,c]) : k ≠ p := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact hn.2.2.1
      · exact hn.2.2.2.2.1
      · exact hn.2.2.2.2.2
    have nz := D.nonzero (hv₀ i hi) (hv₀ j hj) (hv p (by simp)) hij (ni j hj) (ni i hi)
    exact orient_of_side (opposite_orient nz h)
  simp only [edgeOutOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hedges
  rcases hedges with (⟨⟨rfl,hb⟩,hc⟩ | ⟨⟨rfl,hc⟩,ha⟩) | ⟨⟨rfl,ha⟩,hb⟩
  · exact Bracket.fact_intro (a,b,p) (!sg) (test a b (by simp) (by simp) hn.1 sg
        (fun ha => no_fit (inTriangle_of_edges ha (hasSign_sound ht hb) (hasSign_sound ht hc))))
  · exact Bracket.fact_intro (b,c,p) (!sg) (test b c (by simp) (by simp) hn.2.2.2.1 sg
        (fun hb => no_fit (inTriangle_of_edges (hasSign_sound ht ha) hb (hasSign_sound ht hc))))
  · exact Bracket.fact_intro (c,a,p) (!sg) (test c a (by simp) (by simp) (Ne.symm hn.2.1) sg
        (fun hc => no_fit (inTriangle_of_edges (hasSign_sound ht ha) (hasSign_sound ht hb) hc)))


section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)


theorem Core.capacity_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {v : CapacityStep} {sg : Bool} {cap : ℚ}
    (hc : capacityOK tb v sg cap = true) : SFact.Holds V v.target := by
  simp only [capacityOK,Bool.and_eq_true] at hc
  exact capacity_sound_of_bound S.domain ht (S.corner_cap hc.1) hc.2


end

inductive Step
  | plucker (p : Plucker) (f : SFact)
  | capacity (c : CapacityStep) (sg : Bool) (cap : ℚ)

def Step.fact : Step → SFact
  | .plucker _ f => f
  | .capacity c _ _ => c.target

def Step.check (s : Step) (tb : List SFact) : Bool :=
  match s with
  | .plucker p f => p.infer tb == some f
  | .capacity c sg cap => capacityOK tb c sg cap

def replay (tb : List SFact) : List Step → Option (List SFact)
  | [] => some tb
  | s::ss => if s.check tb then replay (s.fact::tb) ss else none

def conclusions (tb : List SFact) (ss : List Step) : List SFact :=
  ss.foldl (fun known s => s.fact::known) tb

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.sign_step (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {s : Step} (hc : s.check tb = true) :
    SFact.Holds V s.fact := by
  cases s with
  | plucker p f => exact Plucker.infer_sound ht (beq_iff_eq.mp hc)
  | capacity c sg cap => exact S.capacity_sound ht hc

theorem Core.replay (S : Core h c d f Y Z P Q R) {tb done : List SFact} {steps : List Step}
    (ht : AllHold (SFact.Holds V) tb) (hc : replay tb steps = some done) :
    AllHold (SFact.Holds V) done := by
  induction steps generalizing tb with
  | nil =>
    have he : tb = done := Option.some.inj hc
    exact he ▸ ht
  | cons s ss ih =>
    by_cases ok : s.check tb = true
    · exact ih (List.forall_mem_cons.mpr ⟨S.sign_step ht ok,ht⟩) (by simpa [LowerCentralThreeCaps.replay,ok] using hc)
    · simp [LowerCentralThreeCaps.replay,ok] at hc

end

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
