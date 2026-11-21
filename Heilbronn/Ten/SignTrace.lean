module

public import Heilbronn.Common.SignTable
public import Heilbronn.Common.Plane

/-! Checking finite orientation deductions from the hand proof. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Ten.SignTrace

open Cover

/-- An ordered triple of labels, retaining the order used in a determinant relation. -/
abbrev Bracket := ℕ × ℕ × ℕ

def Bracket.fact (b : Bracket) (sg : Bool) : SFact := orient b.1 b.2.1 b.2.2 sg

def Bracket.eval (P : ℕ → Point) (b : Bracket) : ℝ := sarea (P b.1) (P b.2.1) (P b.2.2)

def Bracket.read (b : Bracket) (tb : List SFact) : Option Bool :=
  let f := b.fact true
  (lookup tb f.1).map (fun sg => sg == f.2)

theorem Bracket.fact_sound {P : ℕ → Point} (b : Bracket) (sg : Bool)
    (h : SFact.Holds P (b.fact sg)) : OrientHolds sg (b.eval P) := by
  rcases b with ⟨i,j,k⟩
  unfold Bracket.fact orient at h
  simp only [Bracket.eval]
  split_ifs at h <;> simp only [SFact.Holds] at h
  · exact h
  · rwa [sarea_cycle] at h
  · rw [sarea_cycle (P j) (P k) (P i), sarea_cycle (P i) (P j) (P k)] at h
    exact h
  · rwa [sarea_swap₁₂, orientHolds_not] at h
  · rwa [sarea_swap₂₃, orientHolds_not] at h
  · rwa [sarea_swap₁₃, orientHolds_not] at h

theorem Bracket.fact_intro {P : ℕ → Point} (b : Bracket) (sg : Bool)
    (h : OrientHolds sg (b.eval P)) : SFact.Holds P (b.fact sg) := by
  obtain ⟨h₁,h₂,h₃⟩ := orient_idx_ne h
  exact (holds_orient h₁ h₂ h₃).mpr h

theorem Bracket.read_sound {P : ℕ → Point} {tb : List SFact} {b : Bracket} {sg : Bool}
    (h : AllHold (SFact.Holds P) tb) (hr : b.read tb = some sg) :
    OrientHolds sg (b.eval P) := by
  rcases hl : lookup tb (b.fact true).1 with _ | v
  · simp [Bracket.read,hl] at hr
  · have hh := lookup_sound h hl
    have hsg : (v == (b.fact true).2) = sg := by simpa [Bracket.read,hl] using hr
    have e : b.fact sg = ((b.fact true).1,v) := by
      subst sg
      unfold Bracket.fact orient
      split_ifs <;> cases v <;> rfl
    apply b.fact_sound sg
    rw [e]
    exact hh

/-- One of the three terms in the Grassmann–Plücker relation. -/
structure Product where
  left : Bracket
  right : Bracket
  negate : Bool

def Product.eval (p : Product) (P : ℕ → Point) : ℝ :=
  if p.negate then -(p.left.eval P * p.right.eval P) else p.left.eval P * p.right.eval P

/-- The sign of the product of signed real numbers, with an optional minus sign. -/
def productSign (left right negate : Bool) : Bool := (left == right) != negate

private theorem orient_product {x y : ℝ} {l r n : Bool} (hl : OrientHolds l x) (hr : OrientHolds r y) :
    OrientHolds (productSign l r n) (if n then -(x*y) else x*y) := by
  cases l <;> cases r <;> cases n <;> simp [productSign, OrientHolds] at hl hr ⊢
  all_goals first
    | exact mul_pos hl hr
    | exact mul_neg_of_pos_of_neg hl hr
    | exact mul_neg_of_neg_of_pos hl hr
    | exact mul_pos_of_neg_of_neg hl hr

private theorem orient_left {x y : ℝ} {r n sg : Bool} (hr : OrientHolds r y)
    (hp : OrientHolds sg (if n then -(x*y) else x*y)) :
    OrientHolds (productSign sg r n) x := by
  cases r <;> cases n <;> cases sg <;> simp [productSign, OrientHolds] at hr hp ⊢
  all_goals first
    | exact pos_of_mul_pos_left hp hr.le
    | exact neg_of_mul_neg_left hp hr.le
    | exact pos_of_mul_neg_left hp hr.le
    | exact neg_of_mul_pos_left hp hr.le

def Product.read (p : Product) (tb : List SFact) : Option Bool := do
  let l ← p.left.read tb
  let r ← p.right.read tb
  return productSign l r p.negate

theorem Product.read_sound {P : ℕ → Point} {tb : List SFact} {p : Product} {sg : Bool}
    (h : AllHold (SFact.Holds P) tb) (hr : p.read tb = some sg) :
    OrientHolds sg (p.eval P) := by
  rcases hl : p.left.read tb with _ | l <;> rcases hs : p.right.read tb with _ | r <;>
    simp [Product.read, hl, hs] at hr
  rw [← hr]
  exact orient_product (Bracket.read_sound h hl) (Bracket.read_sound h hs)

def Product.infer (p : Product) (tb : List SFact) (sg : Bool) : Option SFact :=
  match p.left.read tb, p.right.read tb with
  | none, some r => some (p.left.fact (productSign sg r p.negate))
  | some l, none => some (p.right.fact (productSign sg l p.negate))
  | _, _ => none

theorem Product.infer_sound {P : ℕ → Point} {tb : List SFact} {p : Product} {sg : Bool} {f : SFact}
    (h : AllHold (SFact.Holds P) tb) (hp : OrientHolds sg (p.eval P)) (hi : p.infer tb sg = some f) :
    SFact.Holds P f := by
  rcases hl : p.left.read tb with _ | l <;> rcases hr : p.right.read tb with _ | r <;>
    simp [Product.infer, hl, hr] at hi
  · rw [← hi]
    exact p.left.fact_intro _ (orient_left (Bracket.read_sound h hr) hp)
  · rw [← hi]
    have hh : OrientHolds sg (if p.negate then -(p.right.eval P * p.left.eval P) else p.right.eval P * p.left.eval P) := by
      rw [mul_comm (p.right.eval P)]
      exact hp
    exact p.right.fact_intro _ (orient_left (Bracket.read_sound h hl) hh)

private theorem orient_remaining {x y z : ℝ} {sg : Bool}
    (he : x + y + z = 0) (hy : OrientHolds sg y) (hz : OrientHolds sg z) : OrientHolds (!sg) x := by
  cases sg <;> simp [OrientHolds] at hy hz ⊢ <;> linarith only [he,hy,hz]

def inferOther (p q r : Product) (tb : List SFact) : Option SFact := do
  let sq ← q.read tb
  let sr ← r.read tb
  if sq == sr then p.infer tb (!sq) else none

theorem inferOther_sound {P : ℕ → Point} {tb : List SFact} {p q r : Product} {f : SFact}
    (h : AllHold (SFact.Holds P) tb) (he : p.eval P + q.eval P + r.eval P = 0)
    (hi : inferOther p q r tb = some f) : SFact.Holds P f := by
  rcases hq : q.read tb with _ | sq <;> rcases hr : r.read tb with _ | sr <;>
    simp [inferOther,hq,hr] at hi
  obtain ⟨rfl, hi⟩ := hi
  exact Product.infer_sound h (orient_remaining he (Product.read_sound h hq) (Product.read_sound h hr)) hi

/-- The pivot followed by the four labels whose two-by-two determinants appear in the relation. -/
structure Plucker where
  pivot : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Plucker.first (p : Plucker) : Product := ⟨(p.pivot,p.a,p.b),(p.pivot,p.c,p.d),false⟩
def Plucker.second (p : Plucker) : Product := ⟨(p.pivot,p.a,p.c),(p.pivot,p.b,p.d),true⟩
def Plucker.third (p : Plucker) : Product := ⟨(p.pivot,p.a,p.d),(p.pivot,p.b,p.c),false⟩

theorem Plucker.relation (P : ℕ → Point) (p : Plucker) :
    p.first.eval P + p.second.eval P + p.third.eval P = 0 := by
  simp only [first, second, third, Product.eval, Bracket.eval, Bool.false_eq_true, ite_false, ite_true]
  unfold sarea
  ring

def Plucker.infer (p : Plucker) (tb : List SFact) : Option SFact :=
  (inferOther p.first p.second p.third tb).orElse (fun _ =>
    (inferOther p.second p.first p.third tb).orElse (fun _ => inferOther p.third p.first p.second tb))

theorem Plucker.infer_sound {P : ℕ → Point} {tb : List SFact} {p : Plucker} {f : SFact}
    (h : AllHold (SFact.Holds P) tb) (hi : p.infer tb = some f) : SFact.Holds P f := by
  have e := p.relation P
  rcases h1 : inferOther p.first p.second p.third tb with _ | v
  · rcases h2 : inferOther p.second p.first p.third tb with _ | w
    · exact inferOther_sound (p := p.third) (q := p.first) (r := p.second) h
        (by linarith only [e]) (by simpa [Plucker.infer,h1,h2] using hi)
    · have e' : w = f := by simpa [Plucker.infer,h1,h2] using hi
      rw [← e']
      exact inferOther_sound h (by linarith only [e]) h2
  · have e' : v = f := by simpa [Plucker.infer,h1] using hi
    rw [← e']
    exact inferOther_sound h e h1

/-- Run the manuscript's deductions, rejecting a missing premise, ambiguous sign or changed result. -/
def applyTrace (tb : List SFact) : List (Plucker × SFact) → Option (List SFact)
  | [] => some tb
  | (rule, expected) :: rest =>
    if rule.infer tb == some expected then applyTrace (expected :: tb) rest else none

theorem applyTrace_sound {P : ℕ → Point} {tb done : List SFact} {steps : List (Plucker × SFact)}
    (h : AllHold (SFact.Holds P) tb) (he : applyTrace tb steps = some done) :
    AllHold (SFact.Holds P) done := by
  induction steps generalizing tb with
  | nil =>
    have e : tb = done := by simpa [applyTrace] using he
    rwa [← e]
  | cons step rest ih =>
    obtain ⟨rule, expected⟩ := step
    simp only [applyTrace, beq_iff_eq] at he
    split_ifs at he with hc
    apply ih ?_ he
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Plucker.infer_sound h hc
    · exact h f hf

end Heilbronn.Ten.SignTrace
