module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.CertificateBox
meta import Heilbronn.Common.DataReader

/-!
# The 86 printed quartic products for the I+II pair
-/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedI

open Cert Cert.Expr

def box : Fin 6 → ℚ × ℚ :=
  ![(103 / 1000, 152 / 1000), (11 / 100, 39 / 100), (795 / 1000, 861 / 1000),
    (48 / 100, 861 / 1000), (12 / 100, 226 / 1000), (279 / 1000, 572 / 1000)]

theorem box_width (i : Fin 6) : (box i).1 < (box i).2 := by
  fin_cases i <;> norm_num [box]

def threshold : Expr := k (93 / 1000)

def coord : Fin 6 → Expr := CertificateBox.coord box

/-- The factors in Section 5 of TYPE_II_R4_MIXED_I.md. -/
inductive Factor
  | affine (i : Fin 15)
  | bottom
  | edge
  | diagonal
  | gap
  | top
  | weighted
  | product
  | relation (positive : Bool)
  deriving DecidableEq

def Factor.expression : Factor → Expr
  | .affine i =>
    if h : i.val < 12 then
      let j : Fin 6 := ⟨i.val / 2, by omega⟩
      if i.val % 2 = 0 then coord j - k (box j).1 else k (box j).2 - coord j
    else match i.val with
      | 12 => coord 2 - coord 0 - k (149 / 20) * threshold
      | 13 => coord 2 - coord 3 - k 2 * threshold
      | _ => coord 2 - coord 0 - coord 5 - k 2 * threshold
  | .bottom => coord 0 * (1 - coord 1) - threshold
  | .edge => coord 1 * (coord 3 - coord 0) + coord 0 * coord 4 - threshold
  | .diagonal => coord 2 * coord 4 - coord 1 * (coord 2 - coord 3) - threshold
  | .gap => (1 - coord 1) * (coord 2 - coord 3) - k 2 * threshold
  | .top => (coord 5 - threshold) * (1 - coord 2) - threshold * (coord 3 - coord 0)
  | .weighted => (coord 2 - coord 3 + (1 - coord 2) * coord 4) * (coord 5 - threshold) -
      (coord 2 - coord 0) * threshold
  | .product => coord 3 * coord 4 - threshold
  | .relation positive =>
    let z := coord 5 - coord 3 + coord 0 + (1 - coord 0) * coord 4
    if positive then z else 0 - z

private def tableNames : List Factor :=
  List.ofFn Factor.affine ++
    [.bottom, .edge, .diagonal, .gap, .top, .weighted, .product, .relation true, .relation false]

private def products : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/TypeII124/MixedI.txt"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem table_false (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (hf : ∀ f : Factor, 0 ≤ f.expression.eval z) : False := by
  apply TableCertificate.row_false (tableNames.map Factor.expression) products (by decide +kernel) z hz
  intro e he
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp he
  exact hf f

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedI
