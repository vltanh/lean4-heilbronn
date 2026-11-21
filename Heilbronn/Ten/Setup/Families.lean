module

public import Heilbronn.Common.Normalization

/-!
# The normalized ten-point families

The named anchors follow the order of the nine-point development. Family N has no corner,
C1 has one corner, C2 has two opposite corners, and Type II has two adjacent corners.
Type III allows a fourth corner. The other points lie in the closed unit square.
See `n10/hand/NORMALIZATION.md`, §§3–6.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten

open Normalization (NoCorner Occupied)

/-- A ten-point configuration with largest least triangle area in the unit square. -/
abbrev IsMaximizer (P : Fin 10 → Point) : Prop := Normalization.IsMaximizer P

/-! ### Family N -/

/-- The conditions on the anchors of family N. -/
def NAnchors (a h b c d f : ℝ) : Prop :=
  0 < a ∧ a < h ∧ h < 1 ∧ 0 < b ∧ b < c ∧ c < 1 ∧ a ≤ d ∧ d ≤ h ∧ b ≤ f ∧ f ≤ c

/-- The configuration of family N: `A, H, B, C, D, F` and the free points `W, X, Y, Z`. -/
def nConfig (a h b c d f : ℝ) (W X Y Z : Point) : Fin 10 → Point :=
  ![(0, a), (0, h), (b, 0), (c, 0), (1, d), (f, 1), W, X, Y, Z]

/-- `P` is a configuration of family N. -/
def IsN (P : Fin 10 → Point) : Prop :=
  ∃ (a h b c d f : ℝ) (W X Y Z : Point), NAnchors a h b c d f ∧
    W ∈ unitSquare ∧ X ∈ unitSquare ∧ Y ∈ unitSquare ∧ Z ∈ unitSquare ∧
    NoCorner P ∧
    P = nConfig a h b c d f W X Y Z

/-! ### Family C1: one occupied corner -/

/-- The conditions on the anchors of family C1 (and of family C2). -/
def C1Anchors (h c d f : ℝ) : Prop :=
  0 < d ∧ d ≤ h ∧ h < 1 ∧ 0 < f ∧ f ≤ c ∧ c < 1

/-- The configuration of family C1: `O, C, D, F, H` and the free points `V, W, X, Y, Z`. -/
def c1Config (h c d f : ℝ) (V W X Y Z : Point) : Fin 10 → Point :=
  ![(0, 0), (c, 0), (1, d), (f, 1), (0, h), V, W, X, Y, Z]

/-- `P` is a configuration of family C1. -/
def IsC1 (P : Fin 10 → Point) : Prop :=
  ∃ (h c d f : ℝ) (V W X Y Z : Point), C1Anchors h c d f ∧
    V ∈ unitSquare ∧ W ∈ unitSquare ∧ X ∈ unitSquare ∧ Y ∈ unitSquare ∧ Z ∈ unitSquare ∧
    ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1) ∧ ¬ Occupied P (1, 1) ∧
    P = c1Config h c d f V W X Y Z

/-! ### Family C2: two opposite occupied corners -/

/-- The configuration of family C2: `A, E, H, C, D, F` and the free points `W, X, Y, Z`. Its anchors
satisfy `C1Anchors`. -/
def c2Config (h c d f : ℝ) (W X Y Z : Point) : Fin 10 → Point :=
  ![(0, 0), (1, 1), (0, h), (c, 0), (1, d), (f, 1), W, X, Y, Z]

/-- `P` is a configuration of family C2. -/
def IsC2 (P : Fin 10 → Point) : Prop :=
  ∃ (h c d f : ℝ) (W X Y Z : Point), C1Anchors h c d f ∧
    W ∈ unitSquare ∧ X ∈ unitSquare ∧ Y ∈ unitSquare ∧ Z ∈ unitSquare ∧
    ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1) ∧
    P = c2Config h c d f W X Y Z

/-! ### Type II: two adjacent occupied corners -/

/-- The configuration of Type II: `D, C, E, B` and the free points `U, V, W, X, Y, Z`. -/
def typeIIConfig (l b : ℝ) (U V W X Y Z : Point) : Fin 10 → Point :=
  ![(0, 1), (1, 1), (0, l), (b, 0), U, V, W, X, Y, Z]

/-- `P` is a configuration of Type II. -/
def IsTypeII (P : Fin 10 → Point) : Prop :=
  ∃ (l b : ℝ) (U V W X Y Z : Point), 0 < b ∧ b < 1 ∧ 0 < l ∧ l < 1 ∧
    U ∈ unitSquare ∧ V ∈ unitSquare ∧ W ∈ unitSquare ∧ X ∈ unitSquare ∧ Y ∈ unitSquare ∧ Z ∈ unitSquare ∧
    ¬ Occupied P (0, 0) ∧ ¬ Occupied P (1, 0) ∧
    P = typeIIConfig l b U V W X Y Z

/-! ### Type III: three occupied corners -/

/-- The configuration of Type III: `A, B, C` and the free points `T, U, V, W, X, Y, Z`. -/
def typeIIIConfig (T U V W X Y Z : Point) : Fin 10 → Point :=
  ![(0, 0), (0, 1), (1, 1), T, U, V, W, X, Y, Z]

/-- `P` is a configuration of Type III. -/
def IsTypeIII (P : Fin 10 → Point) : Prop :=
  ∃ T U V W X Y Z : Point, T ∈ unitSquare ∧ U ∈ unitSquare ∧ V ∈ unitSquare ∧ W ∈ unitSquare ∧
    X ∈ unitSquare ∧ Y ∈ unitSquare ∧ Z ∈ unitSquare ∧ P = typeIIIConfig T U V W X Y Z

end Heilbronn.Ten
