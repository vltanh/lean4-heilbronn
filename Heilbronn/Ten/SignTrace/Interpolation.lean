module

public import Heilbronn.Ten.SignTrace

/-! Verifying the orientation of a point inside an actual triangle. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Ten.SignTrace

open Cover

/-- Strict interpolation across an oriented line. The triangle has positive signed area,
and at least one of its vertices lies strictly on the asserted side. -/
theorem interpolate {A B C X I J : Point} {sg : Bool} (hX : InTriangle X A B C)
    (hA : 0 ≤ sgArea sg (sarea I J A)) (hB : 0 ≤ sgArea sg (sarea I J B))
    (hC : 0 ≤ sgArea sg (sarea I J C))
    (hs : 0 < sgArea sg (sarea I J A) ∨ 0 < sgArea sg (sarea I J B) ∨ 0 < sgArea sg (sarea I J C)) :
    OrientHolds sg (sarea I J X) := by
  have hΔ := inTri_pos hX
  have e :
      sarea A B C * sgArea sg (sarea I J X) =
        sarea B C X * sgArea sg (sarea I J A) + sarea C A X * sgArea sg (sarea I J B) +
        sarea A B X * sgArea sg (sarea I J C) := by
    cases sg <;> simp [sgArea,sarea] <;> ring
  have hmul : 0 < sarea A B C * sgArea sg (sarea I J X) := by
    rw [e]
    obtain ⟨u,v,w⟩ := hX
    have a := mul_nonneg v.le hA
    have b := mul_nonneg w.le hB
    have c := mul_nonneg u.le hC
    rcases hs with h | h | h
    · linarith only [mul_pos v h,b,c]
    · linarith only [a,mul_pos w h,c]
    · linarith only [a,b,mul_pos u h]
  have h := pos_of_mul_pos_right hmul hΔ.le
  cases sg <;> simpa [sgArea,OrientHolds] using h

/-- A printed interpolation rule has an interior point, a containing triangle, the
line endpoints, and the asserted orientation. -/
structure Interpolation where
  point : ℕ
  triangle : Bracket
  start : ℕ
  finish : ℕ
  positive : Bool

def Interpolation.fact (r : Interpolation) : SFact :=
  Bracket.fact (r.start,r.finish,r.point) r.positive

def Interpolation.vertexSign (r : Interpolation) (tb : List SFact) (v : ℕ) : Bool :=
  Bracket.read (r.start,r.finish,v) tb == some r.positive

def Interpolation.vertexSide (r : Interpolation) (tb : List SFact) (v : ℕ) : Bool :=
  (v == r.start || v == r.finish) || r.vertexSign tb v

def Interpolation.check (r : Interpolation) (tb : List SFact) : Bool :=
  let (a,b,c) := r.triangle
  match r.triangle.read tb with
  | none => false
  | some sg =>
    (Bracket.read (a,b,r.point) tb == some sg) &&
    (Bracket.read (b,c,r.point) tb == some sg) &&
    (Bracket.read (c,a,r.point) tb == some sg) &&
    r.vertexSide tb a && r.vertexSide tb b && r.vertexSide tb c &&
    (r.vertexSign tb a || r.vertexSign tb b || r.vertexSign tb c)

private theorem Interpolation.sign_sound {P : ℕ → Point} {r : Interpolation} {tb : List SFact}
    (h : AllHold (SFact.Holds P) tb) {i : ℕ} (hi : r.vertexSign tb i = true) :
    0 < sgArea r.positive (sarea (P r.start) (P r.finish) (P i)) := by
  simp only [vertexSign,beq_iff_eq] at hi
  have hx := Bracket.read_sound h hi
  change 0 < sgArea r.positive (Bracket.eval P (r.start,r.finish,i))
  rw [sgArea_eq_abs hx]
  exact abs_pos.mpr (orient_ne_zero hx)

private theorem Interpolation.side_sound {P : ℕ → Point} {r : Interpolation} {tb : List SFact}
    (h : AllHold (SFact.Holds P) tb) {i : ℕ} (hi : r.vertexSide tb i = true) :
    0 ≤ sgArea r.positive (sarea (P r.start) (P r.finish) (P i)) := by
  simp only [vertexSide,Bool.or_eq_true,beq_iff_eq] at hi
  rcases hi with (he | he) | hs
  · rw [he,sarea_self₁₃]
    cases r.positive <;> simp [sgArea]
  · rw [he,sarea_self₂₃]
    cases r.positive <;> simp [sgArea]
  · exact (sign_sound h hs).le

theorem Interpolation.sound {P : ℕ → Point} {tb : List SFact} {r : Interpolation}
    (h : AllHold (SFact.Holds P) tb) (hr : r.check tb = true) :
    SFact.Holds P r.fact := by
  rcases r with ⟨x,⟨a,b,c⟩,i,j,sg⟩
  rcases hd : Bracket.read (a,b,c) tb with _ | v
  · simp [Interpolation.check,hd] at hr
  simp only [Interpolation.check,hd,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,ha⟩,hb⟩,hc⟩,hp⟩ := hr
  have a₁ := Bracket.read_sound h h₀
  have a₂ := Bracket.read_sound h h₁
  have a₃ := Bracket.read_sound h h₂
  have hA := Interpolation.side_sound h ha
  have hB := Interpolation.side_sound h hb
  have hC := Interpolation.side_sound h hc
  have hSign : 0 < sgArea sg (sarea (P i) (P j) (P a)) ∨
      0 < sgArea sg (sarea (P i) (P j) (P b)) ∨ 0 < sgArea sg (sarea (P i) (P j) (P c)) := by
    rcases hp with (h' | h') | h'
    · exact Or.inl (Interpolation.sign_sound h h')
    · exact Or.inr (Or.inl (Interpolation.sign_sound h h'))
    · exact Or.inr (Or.inr (Interpolation.sign_sound h h'))
  apply Bracket.fact_intro (i,j,x) sg
  rcases inTriangle_of_orient a₁ a₂ a₃ with hX | hX
  · exact interpolate hX hA hB hC hSign
  · exact interpolate hX hA hC hB (by tauto)

end Heilbronn.Ten.SignTrace
