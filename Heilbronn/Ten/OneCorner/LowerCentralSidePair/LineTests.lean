module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain
public import Heilbronn.Ten.SignTrace.Interpolation

/-! Forward and reverse affine line tests in an occupied triangle or quadrilateral. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Pentagon (labelsOK labelsOK_sound QuadLabels hasSign hasSign_sound insideEither insideEither_sound
  quadInside quadInside_sound)
open Cover SignTrace

inductive Hull
  | triangle (t : Bracket)
  | quad (q : QuadLabels)

def Hull.vertices : Hull → List ℕ
  | .triangle (a,b,c) => [a,b,c]
  | .quad (a,b,c,d) => [a,b,c,d]

def Hull.inside (tb : List SFact) (r : ℕ) : Hull → Bool
  | .triangle t => insideEither tb t r
  | .quad q => quadInside tb q r

section
variable {V : ℕ → Point}

theorem Domain.inside_triangle (S : Domain V) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {hull : Hull} {r : ℕ} (hl : labelsOK (r::hull.vertices) = true)
    (hin : hull.inside tb r = true) :
    ∃ a b c, a ∈ hull.vertices ∧ b ∈ hull.vertices ∧ c ∈ hull.vertices ∧
      [a,b,c].Nodup ∧ InTriangle (V r) (V a) (V b) (V c) := by
  obtain ⟨hlt,hnd⟩ := labelsOK_sound hl
  cases hull with
  | triangle p =>
    obtain ⟨a,b,c⟩ := p
    have hn : [a,b,c].Nodup := hnd.of_cons
    rcases insideEither_sound ht hin with h | h
    · exact ⟨a,b,c,by simp [Hull.vertices],by simp [Hull.vertices],by simp [Hull.vertices],hn,h⟩
    · have hn' := (List.Perm.cons a (List.Perm.swap ..)).nodup_iff.mp hn
      exact ⟨a,c,b,by simp [Hull.vertices],by simp [Hull.vertices],by simp [Hull.vertices],hn',h⟩
  | quad q =>
    obtain ⟨a,b,c,d⟩ := q
    have h := quadInside_sound ht hin
    simp [Hull.vertices,List.nodup_cons] at hnd
    have ne := S.nonzero (hlt a (by simp [Hull.vertices])) (hlt c (by simp [Hull.vertices]))
      (hlt r (by simp)) hnd.2.1.2.1 (Ne.symm hnd.1.2.2.1) (Ne.symm hnd.1.1)
    rcases lt_or_gt_of_ne ne with hn | hp
    · have he : 0 < sarea (V c) (V a) (V r) := by rwa [sarea_swap₁₂,neg_pos]
      exact ⟨a,b,c,by simp [Hull.vertices],by simp [Hull.vertices],by simp [Hull.vertices],
        by simp [hnd.2.1.1,hnd.2.1.2.1,hnd.2.2.1.1],⟨h.1,h.2.1,he⟩⟩
    · exact ⟨a,c,d,by simp [Hull.vertices],by simp [Hull.vertices],by simp [Hull.vertices],
        by simp [hnd.2.1.2.1,hnd.2.1.2.2,hnd.2.2.2],⟨hp,h.2.2.1,h.2.2.2⟩⟩

def onSide (tb : List SFact) (i j : ℕ) (sg : Bool) (v : ℕ) : Bool :=
  (v == i || v == j) || hasSign tb (i,j,v) sg

theorem onSide_sound {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {i j v : ℕ} {sg : Bool} (ha : onSide tb i j sg v = true) :
    v = i ∨ v = j ∨ 0 < sgArea sg (sarea (V i) (V j) (V v)) := by
  simp only [onSide,Bool.or_eq_true,beq_iff_eq] at ha
  rcases ha with (ha | ha) | ha
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)
  · right
    right
    have he := hasSign_sound ht ha
    rw [← show Bracket.eval V (i,j,v) = sarea (V i) (V j) (V v) from rfl,sgArea_eq_abs he]
    exact abs_pos.mpr (orient_ne_zero he)

theorem orient_of_side {v : ℝ} {sg : Bool} (h : 0 < sgArea sg v) :
    OrientHolds sg v := by
  cases sg <;> simpa [sgArea,OrientHolds] using h

theorem weak_of_side {i j v : ℕ} {sg : Bool}
    (ha : v = i ∨ v = j ∨ 0 < sgArea sg (sarea (V i) (V j) (V v))) :
    0 ≤ sgArea sg (sarea (V i) (V j) (V v)) := by
  rcases ha with rfl | rfl | h
  · rw [sarea_self₁₃]
    cases sg <;> simp [sgArea]
  · rw [sarea_self₂₃]
    cases sg <;> simp [sgArea]
  · exact h.le

theorem some_strict {a b c i j : ℕ} {sg : Bool} (hn : [a,b,c].Nodup)
    (hA : a = i ∨ a = j ∨ 0 < sgArea sg (sarea (V i) (V j) (V a)))
    (hB : b = i ∨ b = j ∨ 0 < sgArea sg (sarea (V i) (V j) (V b)))
    (hC : c = i ∨ c = j ∨ 0 < sgArea sg (sarea (V i) (V j) (V c))) :
    0 < sgArea sg (sarea (V i) (V j) (V a)) ∨
      0 < sgArea sg (sarea (V i) (V j) (V b)) ∨
      0 < sgArea sg (sarea (V i) (V j) (V c)) := by
  simp [List.nodup_cons] at hn
  rcases hA with hA | hA | hA
  · rcases hB with hB | hB | hB
    · exact (hn.1.1 (hA.trans hB.symm)).elim
    · rcases hC with hC | hC | hC
      · exact (hn.1.2 (hA.trans hC.symm)).elim
      · exact (hn.2 (hB.trans hC.symm)).elim
      · exact Or.inr (Or.inr hC)
    · exact Or.inr (Or.inl hB)
  · rcases hB with hB | hB | hB
    · rcases hC with hC | hC | hC
      · exact (hn.2 (hB.trans hC.symm)).elim
      · exact (hn.1.2 (hA.trans hC.symm)).elim
      · exact Or.inr (Or.inr hC)
    · exact (hn.1.1 (hA.trans hB.symm)).elim
    · exact Or.inr (Or.inl hB)
  · exact Or.inl hA

/-- Affine interpolation is strict on three distinct actual labels on the asserted weak side. -/
theorem Domain.inside_side (S : Domain V) {hull : Hull} {p i j : ℕ} {sg : Bool}
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    (hl : labelsOK (p::hull.vertices) = true) (hin : hull.inside tb p = true)
    (hs : ∀ a ∈ hull.vertices, a = i ∨ a = j ∨ 0 < sgArea sg (sarea (V i) (V j) (V a))) :
    OrientHolds sg (sarea (V i) (V j) (V p)) := by
  obtain ⟨a,b,c,ha,hb,hc,hn,hX⟩ := S.inside_triangle ht hl hin
  have hA := hs a ha
  have hB := hs b hb
  have hC := hs c hc
  have hp := some_strict hn hA hB hC
  exact interpolate hX (weak_of_side hA) (weak_of_side hB) (weak_of_side hC) hp

structure LineTest where
  i : ℕ
  j : ℕ
  p : ℕ
  hull : Hull
  target : ℕ
  sign : Bool

def LineTest.fact (r : LineTest) : SFact := Bracket.fact (r.i,r.j,r.target) r.sign

def LineTest.check (r : LineTest) (tb : List SFact) : Bool :=
  labelsOK (r.p::r.hull.vertices) && r.hull.inside tb r.p &&
    if r.target = r.p then r.hull.vertices.all (onSide tb r.i r.j r.sign)
    else labelsOK [r.i,r.j,r.target] && onSide tb r.i r.j r.sign r.p &&
      r.hull.vertices.all (fun v => v == r.target || onSide tb r.i r.j (!r.sign) v)

theorem opposite_orient {x : ℝ} {sg : Bool} (hn : x ≠ 0) (h : ¬OrientHolds sg x) :
    0 < sgArea (!sg) x := by
  cases sg <;> rcases lt_or_gt_of_ne hn with h' | h' <;>
    simp [OrientHolds,sgArea] at h ⊢ <;> first | exact h' | linarith only [h,h']

theorem LineTest.sound (S : Domain V) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {r : LineTest} (hc : r.check tb = true) : SFact.Holds V r.fact := by
  simp only [LineTest.check,Bool.and_eq_true] at hc
  obtain ⟨⟨hl,hin⟩,hc⟩ := hc
  apply Bracket.fact_intro (r.i,r.j,r.target) r.sign
  change OrientHolds r.sign (sarea (V r.i) (V r.j) (V r.target))
  split_ifs at hc with he
  · rw [he]
    exact S.inside_side ht hl hin (fun v hv => onSide_sound ht (List.all_eq_true.mp hc v hv))
  · simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨htr,hp⟩,hall⟩ := hc
    obtain ⟨hLt,hnd⟩ := labelsOK_sound htr
    simp [List.nodup_cons] at hnd
    by_contra hn
    have nz := S.nonzero (hLt _ (by simp)) (hLt _ (by simp)) (hLt _ (by simp)) hnd.1.1 hnd.2 hnd.1.2
    have ho := S.inside_side ht hl hin (sg := !r.sign) (i := r.i) (j := r.j) (fun v hv => by
      rcases hall v hv with rfl | hn'
      · exact Or.inr (Or.inr (opposite_orient nz hn))
      · exact onSide_sound ht hn')
    rcases onSide_sound ht hp with e | e | hp
    · rw [e,sarea_self₁₃] at ho
      cases hsg : r.sign <;> simpa [OrientHolds,hsg] using ho
    · rw [e,sarea_self₂₃] at ho
      cases hsg : r.sign <;> simpa [OrientHolds,hsg] using ho
    · cases hsg : r.sign <;> simp [sgArea,OrientHolds,hsg] at hp ho <;> linarith only [hp,ho]

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
