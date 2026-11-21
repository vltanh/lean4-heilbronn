module

public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.Signs

/-! The five chord deductions in the same-top-cap case are instances of
a triangle cut. The known line puts all three vertices of the triangle
on the same side, so the point on the line must lie beyond its third edge. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerCaps

open TwoLowerSide Cover SignTrace

structure LineCut where
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  side : Bool

def LineCut.fact (d : LineCut) : SFact := Bracket.fact (d.a,d.b,d.x) true

def LineCut.check (d : LineCut) (tb : List SFact) : Bool :=
  decide (d.a < 10 ∧ d.b < 10 ∧ d.x < 10 ∧ d.a ≠ d.b ∧ d.b ≠ d.x ∧ d.a ≠ d.x) &&
    (Bracket.read (d.a,d.c,d.x) tb == some true &&
    Bracket.read (d.c,d.b,d.x) tb == some true &&
    Bracket.read (d.b,d.x,d.y) tb == some d.side &&
    Bracket.read (d.a,d.x,d.y) tb == some d.side &&
    Bracket.read (d.c,d.x,d.y) tb == some d.side)

theorem LineCut.sound {P : ℕ → Point} {tb : List SFact} {d : LineCut}
    (hn : ∀ i j k : ℕ, i < 10 → j < 10 → k < 10 → i ≠ j → j ≠ k → i ≠ k →
      Bracket.eval P (i,j,k) ≠ 0) (ht : AllHold (SFact.Holds P) tb) (hd : d.check tb = true) :
    d.fact.Holds P := by
  simp only [LineCut.check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
  obtain ⟨⟨ha,hb,hx,hab,hbx,hax⟩,⟨⟨⟨⟨hac,hcb⟩,hbl⟩,hal⟩,hcl⟩⟩ := hd
  apply Bracket.fact_intro
  refine (lt_or_gt_of_ne (hn _ _ _ ha hb hx hab hbx hax)).resolve_left ?_
  intro hneg
  have hba : 0 < sarea (P d.b) (P d.a) (P d.x) := by
    rw [sarea_swap₁₂]
    exact neg_pos.mpr hneg
  exact not_uniform ⟨hba,Bracket.read_sound ht hac,Bracket.read_sound ht hcb⟩ d.side
    (Bracket.read_sound ht hbl) (Bracket.read_sound ht hal) (Bracket.read_sound ht hcl)

inductive TopDeduction
  | basic (d : Deduction)
  | cut (d : LineCut)

def TopDeduction.check (d : TopDeduction) (tb : List SFact) : Bool :=
  match d with
  | .basic t => t.check tb
  | .cut t => t.check tb

def TopDeduction.fact (d : TopDeduction) : SFact :=
  match d with
  | .basic t => t.fact
  | .cut t => t.fact

def topReplay (tb : List SFact) : List TopDeduction → Option (List SFact)
  | [] => some tb
  | d :: tail => if d.check tb then topReplay (d.fact :: tb) tail else none

theorem topReplay_sound {P : ℕ → Point} {tb result : List SFact} {steps : List TopDeduction}
    (hn : ∀ i j k : ℕ, i < 10 → j < 10 → k < 10 → i ≠ j → j ≠ k → i ≠ k →
      Bracket.eval P (i,j,k) ≠ 0) (hh : AllHold (SFact.Holds P) tb)
    (he : topReplay tb steps = some result) : AllHold (SFact.Holds P) result := by
  induction steps generalizing tb with
  | nil =>
    have h : tb = result := Option.some.inj he
    rwa [← h]
  | cons d tail ih =>
    simp only [topReplay] at he
    split_ifs at he with hc
    apply ih ?_ he
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · cases d with
      | basic d =>
        exact replay_sound hn hh (steps := [d]) (result := d.fact :: tb)
          (by simp only [replay,show d.check tb = true from hc,ite_true]) _ (List.mem_cons_self)
      | cut d => exact d.sound hn hh hc
    · exact hh f hf

end Heilbronn.Ten.SixBoundary.TwoLowerCaps
