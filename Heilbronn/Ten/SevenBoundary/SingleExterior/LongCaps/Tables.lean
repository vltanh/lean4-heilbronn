module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Factors
meta import Heilbronn.Common.DataReader

/-! The eight fixed long-cap sums from `N7_LONG_TRIANGLE_CAPS.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsCDG : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 6,
  .triangle 0 1 7,
  .triangle 0 5 7,
  .triangle 0 6 7,
  .BAD,
  .triangle 2 3 4,
  .triangle 2 6 7,
  .triangle 3 4 5,
  .triangle 3 6 7,
  .triangle 4 5 6,
  .EL,
  .EP,
  .triangle 5 6 7,
  .affine 0,
  .affine 10,
  .affine 11,
  .affine 12,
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
  .AHGFE]

private def termsCDG : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/LongCaps/CDG.txt"

theorem rowCDG_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsCDG, 0 ≤ (f.expr .CDG).eval z) : False := by
  apply TableCertificate.row_false (factorsCDG.map (Factor.expr .CDG)) termsCDG (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsCDH : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 3,
  .triangle 0 1 4,
  .triangle 0 1 5,
  .triangle 0 1 7,
  .triangle 0 2 3,
  .triangle 0 2 4,
  .triangle 0 2 6,
  .triangle 0 2 7,
  .triangle 0 3 6,
  .triangle 0 4 5,
  .triangle 0 5 6,
  .triangle 0 6 7,
  .BAD,
  .triangle 1 2 4,
  .triangle 1 2 6,
  .triangle 1 3 4,
  .triangle 1 3 5,
  .triangle 1 4 5,
  .triangle 1 4 6,
  .triangle 1 5 7,
  .triangle 1 6 7,
  .triangle 2 3 4,
  .triangle 2 3 5,
  .triangle 2 3 6,
  .triangle 2 4 6,
  .triangle 2 4 7,
  .triangle 2 5 6,
  .triangle 2 6 7,
  .triangle 3 4 5,
  .triangle 3 4 6,
  .triangle 3 5 6,
  .triangle 3 6 7,
  .triangle 4 5 6,
  .triangle 4 5 7,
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
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .AHGFE,
  .BCDEF,
  .DEFGH]

private def termsCDH : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/LongCaps/CDH.txt"

theorem rowCDH_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsCDH, 0 ≤ (f.expr .CDH).eval z) : False := by
  apply TableCertificate.row_false (factorsCDH.map (Factor.expr .CDH)) termsCDH (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsABE : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 3,
  .triangle 0 1 7,
  .triangle 0 2 7,
  .triangle 0 4 6,
  .triangle 0 5 6,
  .triangle 0 6 7,
  .BAD,
  .triangle 1 2 3,
  .triangle 1 2 4,
  .triangle 1 4 6,
  .triangle 2 3 4,
  .triangle 2 3 6,
  .triangle 3 4 5,
  .triangle 3 5 6,
  .earAGH,
  .earFGH,
  .triangle 4 5 6,
  .triangle 4 5 7,
  .triangle 4 6 7,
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
  .pairBL,
  .pairBR,
  .pairTL,
  .AHGFE,
  .BCDEF,
  .DEFGH,
  .SUP,
  .UABCD]

private def termsABE : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/LongCaps/ABE.txt"

theorem rowABE_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsABE, 0 ≤ (f.expr .ABE).eval z) : False := by
  apply TableCertificate.row_false (factorsABE.map (Factor.expr .ABE)) termsABE (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsABF : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 4,
  .triangle 0 1 6,
  .triangle 0 1 7,
  .triangle 0 2 3,
  .triangle 0 2 5,
  .triangle 0 2 6,
  .triangle 0 4 6,
  .triangle 0 5 6,
  .triangle 0 5 7,
  .triangle 0 6 7,
  .BAD,
  .triangle 1 2 3,
  .triangle 1 2 4,
  .triangle 1 2 5,
  .triangle 1 2 6,
  .triangle 1 2 7,
  .triangle 1 4 6,
  .triangle 1 4 7,
  .triangle 1 5 7,
  .triangle 1 6 7,
  .triangle 2 3 4,
  .triangle 2 3 5,
  .triangle 2 3 6,
  .triangle 2 3 7,
  .triangle 2 4 6,
  .triangle 2 6 7,
  .triangle 3 4 5,
  .triangle 3 5 6,
  .earCDE,
  .earFGH,
  .triangle 4 5 6,
  .triangle 4 5 7,
  .triangle 4 6 7,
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
  .pairBL,
  .pairBR,
  .pairTL,
  .ABCDE,
  .AHGFE,
  .BCDEF,
  .DEFGH,
  .HABCD,
  .SUP,
  .UABCD,
  .UCDEF,
  .UGHAB]

private def termsABF : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/LongCaps/ABF.txt"

theorem rowABF_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsABF, 0 ≤ (f.expr .ABF).eval z) : False := by
  apply TableCertificate.row_false (factorsABF.map (Factor.expr .ABF)) termsABF (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsDGHlo : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 7,
  .BAD,
  .triangle 1 2 3,
  .triangle 2 3 4,
  .triangle 3 4 5,
  .triangle 4 5 6,
  .EL,
  .ER,
  .affine 0,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 13,
  .affine 14,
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
  .affine 3,
  .affine 30,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .pairBL,
  .ABCDE,
  .HABCD]

private def termsDGHlo : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/LongCaps/DGHlo.txt"

theorem rowDGHlo_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsDGHlo, 0 ≤ (f.expr .DGHlo).eval z) : False := by
  apply TableCertificate.row_false (factorsDGHlo.map (Factor.expr .DGHlo)) termsDGHlo (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsDGHhi : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 3,
  .triangle 0 1 4,
  .triangle 0 1 7,
  .triangle 0 2 7,
  .triangle 0 6 7,
  .BAD,
  .triangle 1 2 3,
  .triangle 1 3 7,
  .triangle 1 4 7,
  .triangle 1 6 7,
  .triangle 2 3 4,
  .triangle 2 3 5,
  .triangle 2 4 5,
  .triangle 2 5 6,
  .triangle 3 4 5,
  .triangle 3 5 6,
  .triangle 3 5 7,
  .triangle 4 5 6,
  .EL,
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
  .pairBL,
  .pairBR,
  .ABCDE,
  .BCDEF,
  .HABCD,
  .UBR,
  .UGHAB]

private def termsDGHhi : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/LongCaps/DGHhi.txt"

theorem rowDGHhi_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsDGHhi, 0 ≤ (f.expr .DGHhi).eval z) : False := by
  apply TableCertificate.row_false (factorsDGHhi.map (Factor.expr .DGHhi)) termsDGHhi (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsCGHlo : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 7,
  .BAD,
  .triangle 1 2 3,
  .triangle 1 2 6,
  .triangle 2 3 4,
  .triangle 2 5 6,
  .triangle 3 4 5,
  .triangle 4 5 6,
  .EL,
  .ER,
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
  .pairBL,
  .ABCDE,
  .HABCD,
  .UAEF]

private def termsCGHlo : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/LongCaps/CGHlo.txt"

theorem rowCGHlo_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsCGHlo, 0 ≤ (f.expr .CGHlo).eval z) : False := by
  apply TableCertificate.row_false (factorsCGHlo.map (Factor.expr .CGHlo)) termsCGHlo (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

def factorsCGHhi : List Factor := [
  .triangle 0 1 2,
  .triangle 0 1 3,
  .triangle 0 1 7,
  .triangle 0 2 4,
  .BAD,
  .triangle 1 2 3,
  .triangle 2 3 4,
  .triangle 2 3 6,
  .triangle 2 3 7,
  .triangle 3 4 5,
  .triangle 3 4 6,
  .triangle 4 5 6,
  .triangle 4 5 7,
  .EL,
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
  .pairBL,
  .pairBR,
  .ABCDE,
  .AHGFE,
  .BCDEF,
  .UDGH]

private def termsCGHhi : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/LongCaps/CGHhi.txt"

theorem rowCGHhi_false {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hf : ∀ f ∈ factorsCGHhi, 0 ≤ (f.expr .CGHhi).eval z) : False := by
  apply TableCertificate.row_false (factorsCGHhi.map (Factor.expr .CGHhi)) termsCGHhi (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hm, rfl⟩ := List.mem_map.mp he
  exact hf f hm

end Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
