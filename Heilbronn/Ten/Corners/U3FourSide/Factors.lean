module

public import Heilbronn.Common.CertNotation
public import Heilbronn.Ten.EightBoundary.Tables.Factors

/-!
# Polynomial factors for the four/zero split

The variables are the four pairs of coordinates in increasing horizontal order.
The fixed rational strip is 0 ≤ x ≤ 1 and 0 ≤ y ≤ 31/100. Only the vertical
coordinate needs scaling to interpret the expressions on the unit cube.
-/

@[expose] public section

namespace Heilbronn.Ten.Corners.U3FourSide

open Cert Cert.Expr

/-- The rational doubled area threshold. -/
def threshold : ℚ := 93 / 1000

/-- The height of the enlarged strip. -/
def stripHeight : ℚ := 31 / 100

/-- The fixed corner and the four lower points. -/
def point (i : ℕ) : Expr × Expr :=
  if i = 0 then (0, 0) else (v (2 * (i - 1)), k stripHeight * v (2 * (i - 1) + 1))

/-- The list of affine constraints L0 through L22. -/
def affineFactor (i : ℕ) : Expr :=
  if i < 20 then
    let p := point (i / 5 + 1)
    match i % 5 with
    | 0 => p.1 - k threshold
    | 1 => 1 - p.1
    | 2 => p.2
    | 3 => k stripHeight - p.2
    | _ => p.1 - p.2 - k threshold
  else
    (point (i - 18)).1 - (point (i - 19)).1 - k threshold

/-- The signed clearance of the pair with the top-left corner. -/
def bFactor (i j : ℕ) : Expr := esarea (0, 1) (point i) (point j) - k threshold

/-- The signed clearance of the pair with the top-right corner. -/
def cFactor (i j : ℕ) : Expr := esarea (1, 1) (point i) (point j) - k threshold

/-- The signed clearance of a positively oriented triple in the cyclic order. -/
def triFactor (i j l : ℕ) : Expr := esarea (point i) (point j) (point l) - k threshold

/-- The order predicate for three distinct labels of a five-entry cyclic order. -/
def Follows (order : List ℕ) (i j l : ℕ) : Prop :=
  let a := order.idxOf i
  let b := order.idxOf j
  let c := order.idxOf l
  i ∈ order ∧ j ∈ order ∧ l ∈ order ∧
    0 < (b + 5 - a) % 5 ∧ (b + 5 - a) % 5 < (c + 5 - a) % 5

instance (order : List ℕ) (i j l : ℕ) : Decidable (Follows order i j l) := by
  unfold Follows
  infer_instance

/-- The box, affine separations, and two lower pair clearance signs. -/
structure Frame (z : ℕ → ℝ) : Prop where
  box : ∀ i, 0 ≤ z i ∧ z i ≤ 1
  affineClear : ∀ i, i < 23 → 0 ≤ (affineFactor i).eval z
  bClear : ∀ i j, 0 < i → i < j → j ≤ 4 → 0 ≤ (bFactor i j).eval z
  cClear : ∀ i j, 0 < i → i < j → j ≤ 4 → 0 ≤ (cFactor i j).eval z

end Heilbronn.Ten.Corners.U3FourSide
