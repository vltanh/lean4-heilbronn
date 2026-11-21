module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry

/-! Check repeated supporting-edge deductions in the opposite-side sign tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Cover SignTrace
open Nine.RadialCatalogue (InPolygon)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices)

/-- Vertices of the expanded octagon in the physical determinant labeling. -/
def hullLabel : Fin 8 → Fin 10 := ![0,2,3,8,4,5,9,1]

/-- A test point specified by its offset from the supporting edge or its central label. -/
inductive SupportPoint
  | hull (offset : Fin 8)
  | central (second : Bool)

def SupportPoint.label (edge : Fin 8) : SupportPoint → Fin 10
  | .hull k => hullLabel (edge+k)
  | .central second => if second then 7 else 6

def SupportPoint.strict : SupportPoint → Bool
  | .hull k => decide (1 < k)
  | .central _ => true

/-- Three candidate vertices of a triangle and one endpoint of the supporting edge. -/
structure ExtremeStep where
  edge : Fin 8
  a : SupportPoint
  b : SupportPoint
  c : SupportPoint
  second : Bool
  reverse : Bool

def ExtremeStep.endpoint (s : ExtremeStep) : Fin 10 :=
  hullLabel (s.edge + (if s.second then 1 else 0))

def ExtremeStep.result (s : ExtremeStep) : SFact :=
  let i := (s.a.label s.edge).val
  let j := (s.b.label s.edge).val
  if s.reverse then Bracket.fact (j,i,s.endpoint.val) true
  else Bracket.fact (i,j,s.endpoint.val) false

def ExtremeStep.check (s : ExtremeStep) (tb : List SFact) : Bool :=
  let i := s.a.label s.edge
  let j := s.b.label s.edge
  let k := s.c.label s.edge
  let l := s.endpoint
  s.a.strict && decide (i ≠ j ∧ j ≠ l ∧ i ≠ l) &&
    Bracket.read (j.val,k.val,l.val) tb == some true &&
    Bracket.read (k.val,i.val,l.val) tb == some true

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

private theorem vertex_at_hullLabel (i : Fin 8) : W (hullLabel i).val = V i := by
  fin_cases i <;> rfl

private theorem supportPoint_area_nonneg (p : Placement a h b c e f X)
    (hP : InPolygon V (X 0)) (hQ : InPolygon V (X 1)) (edge : Fin 8) (u : SupportPoint) :
    0 ≤ sarea (V edge) (V (edge+1)) (W (u.label edge).val) := by
  cases u with
  | hull k =>
    rw [SupportPoint.label,vertex_at_hullLabel]
    exact p.vertex_edge_nonneg edge (edge+k)
  | central second =>
    cases second
    · change 0 ≤ sarea (V edge) (V (edge+1)) (X 0)
      simpa only [finRotate_apply] using (hP edge).le
    · change 0 ≤ sarea (V edge) (V (edge+1)) (X 1)
      simpa only [finRotate_apply] using (hQ edge).le

private theorem supportPoint_area_pos (p : Placement a h b c e f X)
    (hP : InPolygon V (X 0)) (hQ : InPolygon V (X 1)) (edge : Fin 8) (u : SupportPoint)
    (hu : u.strict = true) : 0 < sarea (V edge) (V (edge+1)) (W (u.label edge).val) := by
  cases u with
  | hull k =>
    rw [SupportPoint.label,vertex_at_hullLabel]
    exact p.cyclic_area_pos edge (by decide : (0 : Fin 8) < 1) (of_decide_eq_true hu)
  | central second =>
    cases second
    · change 0 < sarea (V edge) (V (edge+1)) (X 0)
      simpa only [finRotate_apply] using hP edge
    · change 0 < sarea (V edge) (V (edge+1)) (X 1)
      simpa only [finRotate_apply] using hQ edge

theorem ExtremeStep.sound (s : ExtremeStep) (p : Placement a h b c e f X)
    (hP : InPolygon V (X 0)) (hQ : InPolygon V (X 1))
    {tb : List SFact} (ht : AllHold (SFact.Holds W) tb) (hc : s.check tb = true) :
    SFact.Holds W s.result := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hs,hd⟩,hb⟩,hc⟩ := hc
  have hz : sarea (V s.edge) (V (s.edge+1)) (W s.endpoint.val) = 0 := by
    unfold ExtremeStep.endpoint
    rw [vertex_at_hullLabel]
    cases hsecond : s.second
    · simpa only [hsecond,Bool.false_eq_true,ite_false,add_zero] using
        sarea_self₁₃ (V s.edge) (V (s.edge+1))
    · simpa only [hsecond,ite_true] using sarea_self₂₃ (V s.edge) (V (s.edge+1))
  have hout := outside_of_support hz (supportPoint_area_pos p hP hQ s.edge s.a hs)
    (supportPoint_area_nonneg p hP hQ s.edge s.b) (supportPoint_area_nonneg p hP hQ s.edge s.c)
  have hneg := negative_of_triangle_outside hout
    (p.actual_noncollinear _ _ _ hd.1 hd.2.1 hd.2.2)
    (Bracket.read_sound ht hb) (Bracket.read_sound ht hc)
  cases hr : s.reverse
  · rw [result,hr]
    exact Bracket.fact_intro _ false hneg
  · rw [result,hr]
    apply Bracket.fact_intro _ true
    change 0 < sarea _ _ _
    rw [sarea_swap₁₂]
    exact neg_pos.mpr hneg

/-- Append a checked group of supporting-edge deductions to the sign table. -/
def applyExtremeSteps (table : List SFact) : List ExtremeStep → Option (List SFact)
  | [] => some table
  | step :: tail => if step.check table then applyExtremeSteps (step.result :: table) tail else none

theorem applyExtremeSteps_sound (p : Placement a h b c e f X)
    (hP : InPolygon V (X 0)) (hQ : InPolygon V (X 1)) {steps : List ExtremeStep}
    {input output : List SFact} (h : AllHold (SFact.Holds W) input)
    (hc : applyExtremeSteps input steps = some output) : AllHold (SFact.Holds W) output := by
  induction steps generalizing input with
  | nil =>
    obtain rfl : input = output := Option.some.inj hc
    exact h
  | cons step tail ih =>
    simp only [applyExtremeSteps] at hc
    split_ifs at hc with hs
    exact ih (List.forall_mem_cons.mpr ⟨step.sound p hP hQ h hs,h⟩) hc

end Heilbronn.Ten.SixBoundary.OppositeCaps
