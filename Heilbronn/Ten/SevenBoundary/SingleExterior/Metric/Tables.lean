module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Factors
meta import Heilbronn.Common.DataReader

/-! The five fixed short-arc sums from `N7_OP_LINE_CAPS.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsBR : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 7,
  .triangle 0 6 7,
  .bad .BR,
  .triangle 1 2 3,
  .triangle 2 3 4,
  .triangle 4 5 6,
  .triangle 4 5 7,
  .triangle 5 6 7,
  .affine 0,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 14,
  .affine 15,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 21,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 5,
  .affine 6,
  .affine 8,
  .affine 9]

private def termsBR : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/SingleExterior/BR.txt"

theorem rowBR_false {z : ℕ → ℝ} (hz : Box z)
    (hf : ∀ f ∈ factorsBR, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsBR.map Factor.expr) termsBR (by decide +kernel)
    _ (unit_mem hz)
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsTR : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 3,
  .triangle 0 1 5,
  .triangle 0 1 7,
  .triangle 0 2 3,
  .triangle 0 6 7,
  .bad .TR,
  .triangle 1 2 3,
  .triangle 1 4 6,
  .triangle 1 5 6,
  .triangle 2 3 4,
  .triangle 2 3 5,
  .triangle 2 3 7,
  .triangle 2 4 5,
  .triangle 3 5 6,
  .triangle 3 5 7,
  .triangle 4 5 6,
  .triangle 4 6 7,
  .EL,
  .EP,
  .triangle 5 6 7,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .AHGFE,
  .BCDEF,
  .DEFGH,
  .HABCD,
  .SUP]

private def termsTR : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/SingleExterior/TR.txt"

theorem rowTR_false {z : ℕ → ℝ} (hz : Box z)
    (hf : ∀ f ∈ factorsTR, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsTR.map Factor.expr) termsTR (by decide +kernel)
    _ (unit_mem hz)
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsABCD : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 4,
  .triangle 0 1 5,
  .triangle 0 1 7,
  .triangle 0 2 4,
  .triangle 0 2 5,
  .triangle 0 6 7,
  .bad .ABCD,
  .triangle 1 2 7,
  .triangle 1 4 5,
  .triangle 2 3 4,
  .triangle 2 4 5,
  .triangle 2 6 7,
  .triangle 3 4 5,
  .triangle 3 5 6,
  .triangle 3 5 7,
  .triangle 3 6 7,
  .triangle 4 5 6,
  .triangle 4 5 7,
  .EP,
  .ER,
  .triangle 5 6 7,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .AHGFE,
  .DEFGH,
  .HABCD,
  .SUP]

private def termsABCD : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/SingleExterior/ABCD.txt"

theorem rowABCD_false {z : ℕ → ℝ} (hz : Box z)
    (hf : ∀ f ∈ factorsABCD, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsABCD.map Factor.expr) termsABCD (by decide +kernel)
    _ (unit_mem hz)
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsCDEF : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 3,
  .triangle 0 1 4,
  .triangle 0 1 6,
  .triangle 0 1 7,
  .triangle 0 2 4,
  .triangle 0 2 6,
  .triangle 0 2 7,
  .triangle 0 3 5,
  .triangle 0 4 5,
  .triangle 0 5 6,
  .triangle 0 5 7,
  .triangle 0 6 7,
  .bad .CDEF,
  .triangle 1 2 3,
  .triangle 1 2 4,
  .triangle 1 2 6,
  .triangle 1 3 5,
  .triangle 1 3 6,
  .triangle 1 3 7,
  .triangle 1 5 7,
  .triangle 1 6 7,
  .triangle 2 3 4,
  .triangle 2 3 5,
  .triangle 2 3 6,
  .triangle 2 3 7,
  .triangle 2 4 6,
  .triangle 2 5 7,
  .triangle 2 6 7,
  .triangle 3 4 5,
  .triangle 3 4 6,
  .triangle 3 6 7,
  .triangle 4 5 6,
  .triangle 4 5 7,
  .triangle 4 6 7,
  .EL,
  .EP,
  .ER,
  .triangle 5 6 7,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .AHGFE,
  .BCDEF,
  .DEFGH,
  .HABCD]

private def termsCDEF : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/SingleExterior/CDEF.txt"

theorem rowCDEF_false {z : ℕ → ℝ} (hz : Box z)
    (hf : ∀ f ∈ factorsCDEF, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsCDEF.map Factor.expr) termsCDEF (by decide +kernel)
    _ (unit_mem hz)
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsGHAB : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 3,
  .triangle 0 1 7,
  .triangle 0 3 5,
  .triangle 0 5 6,
  .triangle 0 6 7,
  .bad .GHAB,
  .triangle 1 2 3,
  .triangle 1 2 4,
  .triangle 1 3 5,
  .triangle 1 3 6,
  .triangle 1 4 5,
  .triangle 1 6 7,
  .triangle 2 3 4,
  .triangle 2 3 6,
  .triangle 2 3 7,
  .triangle 2 4 5,
  .triangle 2 4 7,
  .triangle 2 5 6,
  .triangle 2 6 7,
  .triangle 3 4 5,
  .triangle 3 4 6,
  .triangle 4 5 6,
  .triangle 4 5 7,
  .triangle 4 6 7,
  .ER,
  .triangle 5 6 7,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 19,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .ABCDE,
  .AHGFE,
  .BCDEF,
  .DEFGH]

private def termsGHAB : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/SingleExterior/GHAB.txt"

theorem rowGHAB_false {z : ℕ → ℝ} (hz : Box z)
    (hf : ∀ f ∈ factorsGHAB, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsGHAB.map Factor.expr) termsGHAB (by decide +kernel)
    _ (unit_mem hz)
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
