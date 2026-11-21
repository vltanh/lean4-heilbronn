module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.CertificateBox
meta import Heilbronn.Common.DataReader

/-!
# The two printed cubic rows for the II+III pair
-/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedIII

open Cert Cert.Expr

def box : Fin 10 → ℚ × ℚ :=
  ![(103 / 1000, 152 / 1000), (15 / 100, 39 / 100), (475 / 1000, 685 / 1000),
    (0, 35 / 1000), (951 / 1000, 1), (165 / 1000, 296 / 1000), (798 / 1000, 889 / 1000),
    (165 / 1000, 6 / 10), (33 / 100, 666 / 1000), (165 / 1000, 555 / 1000)]

theorem box_width (i : Fin 10) : (box i).1 < (box i).2 := by
  fin_cases i <;> norm_num [box]

def threshold : Expr := k (93 / 1000)

def coord : Fin 10 → Expr := CertificateBox.coord box

/-- Actual point labels D, C, E, B, H, F, P, Q. -/
def point : Fin 8 → Expr × Expr :=
  ![(0, 1), (1, 1), (0, coord 1), (coord 0, 0), (coord 2, coord 3),
    (coord 4, coord 5), (coord 6, coord 7), (coord 8, coord 9)]

def tri (i j m : Fin 8) : Expr := esarea (point i) (point j) (point m)

def signed (positive : Bool) (i j m : Fin 8) : Expr :=
  (if positive then tri i j m else 0 - tri i j m) - threshold

def affine (i : Fin 27) : Expr :=
  if h : i.val < 20 then
    let j : Fin 10 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then coord j - k (box j).1 else k (box j).2 - coord j
  else
    match i.val with
    | 20 => coord 6 - coord 8 - k (19 / 100)
    | 21 => 1 - threshold
    | 22 => 1 - coord 3 - threshold
    | 23 => 1 - coord 5 - threshold
    | 24 => 1 - coord 7 - threshold
    | 25 => 1 - coord 9 - threshold
    | _ => 1 - coord 1 - threshold

/-- The factor list in the order used by the two data rows. -/
def factors (positive : Bool) : List Expr :=
  List.ofFn affine ++
    [signed false 3 1 7, signed false 1 5 6, signed false 0 5 7, signed false 0 6 7,
     signed true 3 4 5, signed true 4 5 6, signed true 3 6 7, signed true 5 6 7,
     signed true 0 5 6, signed true 0 2 3, signed true 2 3 4,
     tri 1 4 5 - k 3 * threshold, signed positive 2 6 7]

private def positiveProducts : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII124/MixedIIIPositive.txt"

private def negativeProducts : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII124/MixedIIINegative.txt"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem table_false (positive : Bool) (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (hf : ∀ e ∈ factors positive, 0 ≤ e.eval z) : False := by
  cases positive
  · exact TableCertificate.row_false (factors false) negativeProducts (by decide +kernel) z hz hf
  · exact TableCertificate.row_false (factors true) positiveProducts (by decide +kernel) z hz hf

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedIII
