module

public import Heilbronn.Ten.OneCorner.TopTriple.QuadBounds
public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.SignReplay
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SignReplay

/-! Replay the actual determinant deductions in the printed top-word tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (physicalPoint)
open TwoLowerBothSides (CapacityStep edgeOutOK meshOK meshConflictOK)
open LowerCentralSidePair (Domain LineTest onSide onSide_sound some_strict weak_of_side orient_of_side opposite_orient)
open LowerCentralThreeCaps (capacityPremise capacity_sound_of_bound)
open Pentagon (labelsOK labelsOK_sound hasSign hasSign_sound insideEither_sound areaTriangleOK triangleCost
  atLabels MeshLabels meshFacts clustered_false QuadLabels areaQuadOK quadCost)
open CentralPairSidePairTop (pluckerBad pluckerBad_sound)

def supportPremise (tb : List SFact) (t : Bracket) (p i j : ℕ) (sg : Bool) : Bool :=
  (p == i || p == j) && [t.1,t.2.1,t.2.2].all (onSide tb i j sg)

def supportSignCheck (tb : List SFact) (v : CapacityStep) (i j : ℕ) (sg : Bool) : Bool :=
  let (a,b,c) := v.hull
  labelsOK [v.candidate,a,b,c] && supportPremise tb v.hull v.candidate i j sg &&
    ((hasSign tb v.hull true && edgeOutOK tb v true) ||
    (hasSign tb v.hull false && edgeOutOK tb v false))

private theorem inside_of_edges {A B C X : Point} {sg : Bool}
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

private theorem support_excludes {V : ℕ → Point} {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {a b c p i j : ℕ} {sg : Bool} (hl : labelsOK [p,a,b,c] = true)
    (hc : supportPremise tb (a,b,c) p i j sg = true)
    (hin : InsideTriangle (V p) (V a) (V b) (V c)) : False := by
  simp only [supportPremise,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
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
      cases sg <;> simp [OrientHolds] at h
    · rw [e,sarea_self₂₃] at h
      cases sg <;> simp [OrientHolds] at h
  have hn := (labelsOK_sound hl).2.of_cons
  rcases hin with h | h
  · exact hx a b c h (fun v hv => hv) hn
  · exact hx a c b h (fun v hv => by
      simp [List.mem_cons] at hv ⊢
      tauto)
      ((List.Perm.cons a (List.Perm.swap ..)).nodup_iff.mp hn)

theorem support_sign {V : ℕ → Point} (S : Domain V) {tb : List SFact}
    {i j : ℕ} {sg : Bool}
    (ht : AllHold (SFact.Holds V) tb) {v : CapacityStep}
    (hc : supportSignCheck tb v i j sg = true) : SFact.Holds V v.target := by
  rcases v with ⟨⟨a,b,c⟩,ps,p,target⟩
  simp only [supportSignCheck,Bool.and_eq_true,Bool.or_eq_true] at hc
  obtain ⟨⟨hl,hr⟩,hedges⟩ := hc
  have no_fit := support_excludes ht hl hr
  obtain ⟨hv,hn⟩ := labelsOK_sound hl
  have test (i j : ℕ) (hi : i ∈ [a,b,c]) (hj : j ∈ [a,b,c]) (hij : i ≠ j)
      (sg : Bool) (h : OrientHolds sg (sarea (V i) (V j) (V p)) → False) :
      OrientHolds (!sg) (sarea (V i) (V j) (V p)) := by
    have ni (k : ℕ) (hk : k ∈ [a,b,c]) : k ≠ p := fun e => (List.nodup_cons.mp hn).1 (e ▸ hk)
    have nz := S.nonzero (hv i (List.mem_cons_of_mem _ hi)) (hv j (List.mem_cons_of_mem _ hj))
      (hv p (by simp)) hij (ni j hj) (ni i hi)
    exact orient_of_side (opposite_orient nz h)
  have abc := hn.of_cons
  simp [List.nodup_cons] at abc
  have finish (sg : Bool) (hh : edgeOutOK tb ⟨(a,b,c),ps,p,target⟩ sg = true) :
      SFact.Holds V target := by
    simp only [edgeOutOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
    rcases hh with (⟨⟨rfl,hb⟩,hc⟩ | ⟨⟨rfl,hc⟩,ha⟩) | ⟨⟨rfl,ha⟩,hb⟩
    · exact Bracket.fact_intro (a,b,p) (!sg) (test a b (by simp) (by simp) abc.1.1 sg
        (fun ha => no_fit (inside_of_edges ha (hasSign_sound ht hb) (hasSign_sound ht hc))))
    · exact Bracket.fact_intro (b,c,p) (!sg) (test b c (by simp) (by simp) abc.2 sg
        (fun hb => no_fit (inside_of_edges (hasSign_sound ht ha) hb (hasSign_sound ht hc))))
    · exact Bracket.fact_intro (c,a,p) (!sg) (test c a (by simp) (by simp) (Ne.symm abc.1.2) sg
        (fun hc => no_fit (inside_of_edges (hasSign_sound ht ha) (hasSign_sound ht hb) hc)))
  exact hedges.elim (fun h => finish true h.2) (fun h => finish false h.2)


inductive SignStep
  | box (t : Bracket) (sg : Bool) (cap : ℚ)
  | plucker (p : Plucker) (f : SFact)
  | capacity (c : CapacityStep) (sg : Bool) (cap : ℚ)
  | quadrilateral (c : QuadCapacity)
  | support (c : CapacityStep) (i j : ℕ) (sg : Bool)
  | line (l : LineTest)
  | mesh (l : MeshLabels) (sg : Bool)

def SignStep.facts : SignStep → List SFact
  | .box t sg _ => [t.fact sg]
  | .plucker _ f => [f]
  | .capacity c _ _ | .support c _ _ _ => [c.target]
  | .quadrilateral c => [c.target]
  | .line l => [l.fact]
  | .mesh l sg => meshFacts l sg

def SignStep.check (scope : Scope) (b : Box) (tb : List SFact) : SignStep → Bool
  | .box t sg cap => labelsOK [t.1,t.2.1,t.2.2] && boxCap scope b t (!sg) cap && decide (cap < 93/1000)
  | .plucker p f => p.infer tb == some f
  | .capacity c sg cap => boxCap scope b c.hull sg cap && capacityPremise tb c sg cap
  | .quadrilateral c => c.check scope b tb
  | .support c i j sg => supportSignCheck tb c i j sg
  | .line l => l.check tb
  | .mesh l sg => meshOK tb l sg

def replaySigns (scope : Scope) (b : Box) (tb : List SFact) : List SignStep → Option (List SFact)
  | [] => some tb
  | a::as => if a.check scope b tb then replaySigns scope b (a.facts++tb) as else none

theorem replaySigns_append (scope : Scope) (b : Box) (tb : List SFact) (xs ys : List SignStep) :
    replaySigns scope b tb (xs ++ ys) =
      (replaySigns scope b tb xs).bind (fun next => replaySigns scope b next ys) := by
  induction xs generalizing tb with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,replaySigns]
    split_ifs with h
    · exact ih (SignStep.facts a ++ tb)
    · rfl

theorem SignStep.sound {scope : Scope} {b : Box} {x : ℕ → ℝ} (S : Domain (physicalPoint x))
    (hb : b.Holds (tableCoordinates scope.hasLower x)) {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint x)) tb)
    {a : SignStep} (hc : a.check scope b tb = true) : AllHold (SFact.Holds (physicalPoint x)) a.facts := by
  cases a with
  | box t sg cap =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    intro p hp
    obtain rfl : p = t.fact sg := List.mem_singleton.mp hp
    exact box_forces_sign S hb hc.1.1 hc.1.2 hc.2
  | plucker p f =>
    intro u hu
    obtain rfl : u = f := List.mem_singleton.mp hu
    exact p.infer_sound ht (beq_iff_eq.mp hc)
  | capacity c sg cap =>
    simp only [check,Bool.and_eq_true] at hc
    intro p hp
    obtain rfl : p = c.target := List.mem_singleton.mp hp
    exact capacity_sound_of_bound S ht (boxCap_sound hb hc.1) hc.2
  | quadrilateral c =>
    intro p hp
    obtain rfl : p = c.target := List.mem_singleton.mp hp
    exact c.sound S hb ht hc
  | support c i j sg =>
    intro p hp
    obtain rfl : p = c.target := List.mem_singleton.mp hp
    exact support_sign S ht hc
  | line l =>
    intro p hp
    obtain rfl : p = l.fact := List.mem_singleton.mp hp
    exact l.sound S ht hc
  | mesh l sg => exact S.mesh_facts ht hc

theorem replaySigns_compose {scope : Scope} {box : Box} {tb mid final : List SFact}
    {xs ys : List SignStep} (h₁ : replaySigns scope box tb xs = some mid)
    (h₂ : replaySigns scope box mid ys = some final) :
    replaySigns scope box tb (xs ++ ys) = some final := by
  rw [replaySigns_append,h₁]
  exact h₂

theorem replaySigns_sound {scope : Scope} {b : Box} {x : ℕ → ℝ} (S : Domain (physicalPoint x))
    (hb : b.Holds (tableCoordinates scope.hasLower x)) {tb out : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint x)) tb) {steps : List SignStep}
    (hc : replaySigns scope b tb steps = some out) : AllHold (SFact.Holds (physicalPoint x)) out := by
  induction steps generalizing tb with
  | nil => exact (Option.some.inj hc) ▸ ht
  | cons a as ih =>
    by_cases h : a.check scope b tb = true
    · exact ih ((a.sound S hb ht h).append ht) (by simpa [replaySigns,h] using hc)
    · simp [replaySigns,h] at hc

inductive GeometryEnd
  | cluster (a b c r p q : ℕ)
  | plucker (p : Plucker)
  | unsigned (t : Bracket) (positive negative : ℚ)
  | capacity (t : Bracket) (sg : Bool) (inside : List ℕ) (cap : ℚ)
  | quadrilateral (q : QuadLabels) (inside : List ℕ) (cap : ℚ)
  | mesh (l : MeshLabels) (sg : Bool)

def GeometryEnd.check (scope : Scope) (b : Box) (tb : List SFact) : GeometryEnd → Bool
  | .cluster a b c r p q => (LowerCentralSidePair.GeometricEnd.cluster a b c r p q).check tb
  | .plucker p => pluckerBad tb p
  | .unsigned t p n => labelsOK [t.1,t.2.1,t.2.2] && boxCap scope b t true p && boxCap scope b t false n &&
    decide (p < 93/1000 ∧ n < 93/1000)
  | .capacity t sg xs upper => areaTriangleOK tb t sg xs && boxCap scope b t sg upper &&
    decide (upper < triangleCost xs.length)
  | .quadrilateral q xs upper => areaQuadOK tb q true xs && quadCap scope b q upper &&
    decide (upper < quadCost xs.length)
  | .mesh l sg => meshConflictOK tb l sg

theorem GeometryEnd.sound {scope : Scope} {b : Box} {x : ℕ → ℝ} (S : Domain (physicalPoint x))
    (hb : b.Holds (tableCoordinates scope.hasLower x)) {tb : List SFact}
    (ht : AllHold (SFact.Holds (physicalPoint x)) tb) {a : GeometryEnd}
    (hc : a.check scope b tb = true) : False := by
  let V := physicalPoint x
  cases a with
  | cluster a b c r p q =>
    simp only [check,LowerCentralSidePair.GeometricEnd.check,Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hl,hr⟩,hp⟩,hq⟩,hp'⟩,hq'⟩ := hc
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
    have hm := S.selection [a,b,c,r,p,q] (by simp) hLt hnd
    have he : atLabels V [a,b,c,r,p,q] = ![V a,V b,V c,V r,V p,V q] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hm
    have hsq : ∀ j ∈ [a,b,c,r,p,q], V j ∈ unitSquare :=
      fun j hj => S.square_physical ⟨j,hLt j hj⟩
    exact clustered_false (hsq a (by simp)) (hsq b (by simp)) (hsq c (by simp))
      (insideEither_sound ht hr) (insideEither_sound ht hp) (insideEither_sound ht hq)
      (insideEither_sound ht hp') (insideEither_sound ht hq') hm
  | plucker p => exact pluckerBad_sound ht hc
  | capacity t sg xs upper =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have low := S.triangle_checked ht hc.1.1
    have hi := boxCap_sound hb hc.1.2
    exact (low.trans hi).not_gt (by exact_mod_cast hc.2)
  | quadrilateral q xs upper =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    have low := S.quad_checked ht hc.1.1
    have hi := quadCap_sound hb hc.1.2
    exact (low.trans hi).not_gt (by exact_mod_cast hc.2)
  | unsigned t p n =>
    rcases t with ⟨a,b,c⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    -- Use the two signed caps against the actual absolute clearance.
    obtain ⟨hLt,hnd⟩ := labelsOK_sound hc.1.1.1
    simp [List.nodup_cons] at hnd
    have hm := S.abs_clearance (hLt a (by simp)) (hLt b (by simp)) (hLt c (by simp)) hnd.1.1 hnd.2 hnd.1.2
    have upP : sarea (V a) (V b) (V c) ≤ p := boxCap_sound hb hc.1.1.2
    have upN : -sarea (V a) (V b) (V c) ≤ n := boxCap_sound hb hc.1.2
    have gc (t : ℚ) (h : t < 93/1000) : (t : ℝ) < 93/1000 := by
      have h' : (t : ℝ) < ((93/1000 : ℚ) : ℝ) := Rat.cast_lt.mpr h
      norm_num at h' ⊢
      exact h'
    rcases le_total 0 (sarea (V a) (V b) (V c)) with h | h
    · rw [abs_of_nonneg h] at hm
      exact (hm.trans upP).not_gt (gc p hc.2.1)
    · rw [abs_of_nonpos h] at hm
      exact (hm.trans upN).not_gt (gc n hc.2.2)
  | mesh l sg =>
    simp only [check,meshConflictOK,Bool.and_eq_true] at hc
    obtain ⟨f,hf,hn⟩ := List.any_eq_true.mp hc.2
    have hm := S.mesh_facts ht hc.1 f hf
    have hg := lookup_sound ht (beq_iff_eq.mp hn)
    obtain ⟨u,b⟩ := f
    cases b <;> simp [SFact.Holds,OrientHolds] at hm hg <;> linarith

end Heilbronn.Ten.OneCorner.TopTriple
