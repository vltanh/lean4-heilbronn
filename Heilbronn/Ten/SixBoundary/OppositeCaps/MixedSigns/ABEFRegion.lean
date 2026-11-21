module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF

/-! The three coordinate regions of the mixed AB/EF crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF

inductive Region
  | good
  | lowx
  | lowy

/-- The two comparisons to the lower contact coordinates determine the region. -/
def Region.Order (a b : ℝ) (P : Point) : Region → Prop
  | .good => b ≤ P.1 ∧ a ≤ P.2
  | .lowx => P.1 ≤ b
  | .lowy => b ≤ P.1 ∧ P.2 ≤ a

/-- A mixed placement together with the coordinate comparisons of its region. -/
structure RegionalPlacement (r : Region) (a h b c e f : ℝ) (X : Fin 4 → Point) : Prop
    extends MixedPlacement a h b c e f X where
  order : r.Order a b (X 0)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF
