module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.CertificateBox
meta import Heilbronn.Common.DataReader

/-!
# The 76 printed cubic products for the two-upper cut
-/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular.TwoUpperTable

open Cert Cert.Expr

def threshold : ℚ := 93 / 1000
def kLower : ℚ := 149 / 20
def gammaLower : ℚ := 177 / 20
def bLower : ℚ := threshold / (89 / 100)

/-- The manuscript order is lambda, b, 1-r, v, zx, zy, xx, xy, yx, yy, px, py. -/
def box : Fin 12 → ℚ × ℚ :=
  let s := threshold
  let K := kLower
  let G := gammaLower
  let b := bLower
  ![(11 / 100, 1 - K * s / (1 - s)), (b, 1 - G * s), (0, 1 - b - G * s),
    (0, 81 / 1000), (b + 4 * s, 1 - 3 * s), (311 / 1000, 585 / 1000),
    (b + (G - 1) * s, 1 - s), (311 / 1000, 585 / 1000),
    (s / (185 / 1000), 1 - 3 * s), (s / (1 - 3 * s), 185 / 1000),
    (s + 3 * s * b, 1 - K * s), (9 / 20, 1 - 3 * s)]

theorem box_width (i : Fin 12) : (box i).1 < (box i).2 := by
  fin_cases i <;> norm_num [box, threshold, kLower, gammaLower, bLower]

def coord : Fin 12 → Expr := CertificateBox.coord box

/-- Actual labels D, C, E, B, P, R, X, Y, Z. -/
def point : Fin 9 → Expr × Expr :=
  ![(0, 1), (1, 1), (0, coord 0), (coord 1, 0), (coord 10, coord 11), (1 - coord 2, coord 3),
    (coord 6, coord 7), (coord 8, coord 9), (coord 4, coord 5)]

def tri (i j m : Fin 9) : Expr := esarea (point i) (point j) (point m)

def signed (positive : Bool) (i j m : Fin 9) : Expr :=
  (if positive then tri i j m else 0 - tri i j m) - k threshold

def affine (i : Fin 31) : Expr :=
  if h : i.val < 24 then
    let j : Fin 12 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then coord j - k (box j).1 else k (box j).2 - coord j
  else
    match i.val with
    | 24 => coord 11 - coord 10 - k threshold
    | 25 => 1 - coord 0 - k threshold
    | 26 => 1 - coord 3 - k threshold
    | 27 => 1 - coord 5 - k threshold
    | 28 => 1 - coord 7 - k threshold
    | 29 => 1 - coord 9 - k threshold
    | _ => 1 - coord 11 - k threshold

def outerBudget : Expr := tri 3 5 1 - k (gammaLower * threshold)

def baseComplement : Expr := tri 3 5 1 - tri 1 3 8 - k ((gammaLower - 1) * threshold)

/-- The factor list in the order used by the manuscript row. -/
def factors : List Expr :=
  List.ofFn affine ++
    [signed true 0 2 3, signed true 0 3 4, signed false 0 5 4, signed true 1 2 8,
     signed false 1 2 4, signed true 1 3 8, signed false 1 5 6, signed false 1 6 7,
     signed true 2 3 7, signed true 2 3 4, signed false 2 8 6, signed true 2 8 4,
     signed false 3 8 6, signed false 3 6 7, signed false 5 8 6, signed true 5 8 7,
     signed true 5 8 4, signed false 5 7 4, signed false 8 6 7, signed true 0 7 8,
     signed true 0 8 6, signed true 0 4 7, signed true 4 7 8, signed true 4 8 6,
     outerBudget, baseComplement]

private def products : List (ℤ × List ℕ) :=
  term_rows% "../../../../Data/TypeII124/TwoUpper.txt"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem table_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (hf : ∀ e ∈ factors, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factors products (by decide +kernel) z hz hf

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular.TwoUpperTable
