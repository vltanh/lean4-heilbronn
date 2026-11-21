module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarAreas
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Barycentric

/-! Replay a printed bound on an affine test at an interior point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Pentagon (triangleInside triangleInside_sound hasSign_sound)
open Cover SignTrace

structure BaryTest where
  hull : Bracket
  point : ℕ
  start : ℕ
  finish : ℕ
  sign : Bool

def BaryTest.target (r : BaryTest) : Bracket := (r.start,r.finish,r.point)

/-- The bound for a vertex is zero at an endpoint, and otherwise uses the area interval. -/
def BaryTest.vertex (r : BaryTest) (tb : List SFact) (b : ScalarBox) (v : ℕ) : Option ℚ :=
  if v = r.start ∨ v = r.finish then some 0
  else do
    let t : Bracket := (r.start,r.finish,v)
    if !valid t then none else
      let sg ← t.read tb
      some (if sg = r.sign then b.2 (areaIndex t) else -b.1 (areaIndex t))

def BaryTest.upperAt (r : BaryTest) (tb : List SFact) (b : ScalarBox) : Option ℚ :=
  let (a,c,d) := r.hull
  let t := r.point
  let n := b.2 (areaIndex r.hull)
  let u := b.1 (areaIndex (c,d,t))
  let v := b.1 (areaIndex (d,a,t))
  let w := b.1 (areaIndex (a,c,t))
  if valid r.hull && valid (c,d,t) && valid (d,a,t) && valid (a,c,t) &&
    triangleInside tb r.hull true r.point && decide (0 < n ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) then do
    let x ← r.vertex tb b a
    let y ← r.vertex tb b c
    let z ← r.vertex tb b d
    some ((u*x+v*y+w*z+(n-(u+v+w))*max x (max y z))/n)
  else none

private theorem mirror_sign (sg : Bool) (x : ℝ) : sgArea (!sg) x = -sgArea sg x := by
  cases sg <;> simp [sgArea]

private theorem otherBool {u v : Bool} (h : u ≠ v) : v = !u := by
  cases u <;> cases v <;> simp_all

section
variable {V : ℕ → Point}

private theorem BaryTest.vertex_sound (r : BaryTest) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {b : ScalarBox} (hb : b.Holds (areaVars V)) {v : ℕ} {x : ℚ} (hc : r.vertex tb b v = some x) :
    sgArea r.sign (sarea (V r.start) (V r.finish) (V v)) ≤ (x : ℝ) := by
  unfold BaryTest.vertex at hc
  split_ifs at hc with he
  · obtain rfl : x = 0 := (Option.some.inj hc).symm
    rcases he with rfl | rfl
    · simp [sarea_self₁₃,sgArea]
    · simp [sarea_self₂₃,sgArea]
  · let t : Bracket := (r.start,r.finish,v)
    by_cases hv : valid t = true
    · rcases hr : t.read tb with _ | sg
      · simp [t,hv,hr] at hc
      · simp only [← show t = (r.start,r.finish,v) from rfl,hv,Bool.not_true,Bool.false_eq_true,
          ite_false,hr] at hc
        change some (if sg = r.sign then b.2 (areaIndex t) else -b.1 (areaIndex t)) = some x at hc
        have h := signed_areaVars_index t sg ht hv hr
        change sgArea r.sign (t.eval V) ≤ (x : ℝ)
        obtain rfl := (Option.some.inj hc).symm
        by_cases hs : sg = r.sign
        · subst sg
          simpa only [h,ite_true] using (hb (areaIndex t)).2
        · have he : r.sign = !sg := otherBool hs
          rw [if_neg hs,Rat.cast_neg,he,mirror_sign,h]
          exact neg_le_neg (hb (areaIndex t)).1
    · have hv' : valid t = false := Bool.eq_false_of_not_eq_true hv
      simp [t,hv'] at hc

theorem BaryTest.upperAt_sound (r : BaryTest) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {b : ScalarBox} (hb : b.Holds (areaVars V)) {value : ℚ} (hc : r.upperAt tb b = some value) :
    sgArea r.sign (r.target.eval V) ≤ (value : ℝ) := by
  rcases r with ⟨⟨a,b',c⟩,p,i,j,sg⟩
  let r : BaryTest := ⟨(a,b',c),p,i,j,sg⟩
  let n := b.2 (areaIndex (a,b',c))
  let u := b.1 (areaIndex (b',c,p))
  let v := b.1 (areaIndex (c,a,p))
  let w := b.1 (areaIndex (a,b',p))
  change r.upperAt tb b = some value at hc
  unfold BaryTest.upperAt at hc
  change (if valid (a,b',c) && valid (b',c,p) && valid (c,a,p) && valid (a,b',p) &&
    triangleInside tb (a,b',c) true p && decide (0 < n ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) then _ else _) =
    some value at hc
  split_ifs at hc with hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hT,hU⟩,hV⟩,hW⟩,hI⟩,hRat⟩ := hs
  have hI' : InTriangle (V p) (V a) (V b') (V c) := by
    simp only [triangleInside,Bool.and_eq_true] at hI
    exact ⟨hasSign_sound ht hI.1.1,hasSign_sound ht hI.1.2,hasSign_sound ht hI.2⟩
  have hT' := (hb (areaIndex (a,b',c))).2
  have hU' := (hb (areaIndex (b',c,p))).1
  have hV' := (hb (areaIndex (c,a,p))).1
  have hW' := (hb (areaIndex (a,b',p))).1
  rw [areaVars_index _ hT,Bracket.eval,abs_of_pos (inTri_pos hI')] at hT'
  rw [areaVars_index _ hU,Bracket.eval,abs_of_pos hI'.2.1] at hU'
  rw [areaVars_index _ hV,Bracket.eval,abs_of_pos hI'.2.2] at hV'
  rw [areaVars_index _ hW,Bracket.eval,abs_of_pos hI'.1] at hW'
  rcases hx : r.vertex tb b a with _ | x
  · simp [hx] at hc
  rcases hy : r.vertex tb b b' with _ | y
  · simp [hx,hy] at hc
  rcases hz : r.vertex tb b c with _ | z
  · simp [hx,hy,hz] at hc
  simp only [hx,hy,hz] at hc
  change some ((u*x+v*y+w*z+(n-(u+v+w))*max x (max y z))/n) = some value at hc
  obtain rfl := (Option.some.inj hc).symm
  have h := bary_upper hI' sg hT' (by exact_mod_cast hRat.2.1)
    (by exact_mod_cast hRat.2.2.1) (by exact_mod_cast hRat.2.2.2) hU' hV' hW'
    (r.vertex_sound ht hb hx) (r.vertex_sound ht hb hy) (r.vertex_sound ht hb hz)
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_max,BaryTest.target,Bracket.eval,r,n,u,v,w] using h

end

def BaryTest.check (r : BaryTest) (tb : List SFact) (facts : List Endpoint) (out : Endpoint) : Bool :=
  match r.upperAt tb (scalarBox facts), r.target.read tb with
  | some q, some sg =>
    valid r.target && (out.index == areaIndex r.target) &&
      if sg = r.sign then !out.lower && decide (q ≤ out.value)
      else out.lower && decide (out.value ≤ -q)
  | _, _ => false

theorem BaryTest.sound (r : BaryTest) {V : ℕ → Point} {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {facts : List Endpoint} {out : Endpoint}
    (hn : ∀ i, 0 ≤ areaVars V i ∧ areaVars V i ≤ 1)
    (hf : ∀ e ∈ facts, e.Holds (areaVars V)) (hc : r.check tb facts out = true) :
    out.Holds (areaVars V) := by
  rcases he : r.upperAt tb (scalarBox facts) with _ | q
  · simp [BaryTest.check,he] at hc
  rcases hs : r.target.read tb with _ | sg
  · simp [BaryTest.check,he,hs] at hc
  simp only [BaryTest.check,he,hs,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨hv,hi⟩,hc⟩ := hc
  have hb := r.upperAt_sound ht (scalarBox_sound hn hf) he
  have h := signed_areaVars_index r.target sg ht hv hs
  split_ifs at hc with hp
  · simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hc
    simp only [Endpoint.Holds,hc.1,hi,Bool.false_eq_true,ite_false]
    subst sg
    exact (h ▸ hb).trans (by exact_mod_cast hc.2)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [Endpoint.Holds,hc.1,hi,ite_true]
    have hh : r.sign = !sg := otherBool hp
    rw [hh,mirror_sign,h] at hb
    have hq : (out.value : ℝ) ≤ -(q : ℝ) := by exact_mod_cast hc.2
    linarith only [hb,hq]

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
