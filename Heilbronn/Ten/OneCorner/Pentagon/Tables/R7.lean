module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR7m : List Factor := [
  .triangle (0,1,2) false [5,6,7],
  .triangle (2,3,4) true [8,9],
  .quad (0,8,4,1) true [5,6],
  .triangle (0,1,8) false [5,6],
  .triangle (0,1,9) false [5,6],
  .ear .CDF_dmin,
  .ear .CDF_fmax,
  .drop 10 (0,1,8) [5,6],
  .quad (1,2,3,4) true [8,9],
  .drop 12 (0,1,9) [5,6],
  .triangle (2,3,8) true [9],
  .affine 1,
  .affine 11,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 3,
  .affine 30,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .triangle (2,4,8) false [],
  .triangle (2,8,9) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (0,5,8) false [],
  .triangle (2,3,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (1,3,4) true []]

private def termsR7m : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R7m.txt"

theorem rowR7m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR7m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR7m.map Factor.expr) termsR7m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR7pmpmmm : List Factor := [
  .triangle (2,3,4) true [8,9],
  .mesh (0,1,9,5,6,7) true 2,
  .quad (1,5,9,3) true [8],
  .triangle (0,1,8) false [6],
  .triangle (0,8,9) false [5,7],
  .ear .CDF_dmin,
  .ear .CDF_fmax,
  .drop 10 (0,1,8) [6],
  .quad (0,2,9,1) true [5,6,7],
  .drop 12 (0,1,9) [5,6,7],
  .triangle (1,3,9) false [8],
  .affine 0,
  .affine 20,
  .affine 21,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 34,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 7,
  .triangle (2,4,8) false [],
  .triangle (2,4,9) false [],
  .triangle (2,8,9) false [],
  .triangle (2,5,9) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,4,8) false [],
  .triangle (0,3,9) false [],
  .triangle (2,3,9) true [],
  .triangle (1,2,9) true [],
  .triangle (1,3,4) true []]

private def termsR7pmpmmm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R7pmpmmm.txt"

theorem rowR7pmpmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR7pmpmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR7pmpmmm.map Factor.expr) termsR7pmpmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR7pmpmmpm : List Factor := [
  .triangle (2,3,4) true [8,9],
  .triangle (0,8,9) false [5],
  .triangle (2,7,8) false [5],
  .triangle (7,8,9) false [5],
  .spread (0,2,3,1) true 7 8 2 1 false (1457/250),
  .quad (0,7,4,1) true [6],
  .quad (0,8,4,1) true [6],
  .quad (0,2,9,5) true [7],
  .quad (0,9,3,8) true [5],
  .quad (0,7,9,8) true [5],
  .quad (1,9,3,4) true [8],
  .triangle (0,1,9) false [5,6],
  .ear .CDF_dmin,
  .ear .CDF_fmax,
  .drop 10 (0,1,8) [6],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [5,6],
  .drop 13 (0,2,9) [7],
  .triangle (0,1,7) false [6],
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 33,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle (2,4,8) false [],
  .triangle (2,8,9) false [],
  .triangle (4,8,9) false [],
  .triangle (4,5,7) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (0,4,5) false [],
  .triangle (0,5,9) false [],
  .triangle (0,5,7) false [],
  .triangle (5,8,9) false [],
  .triangle (5,7,8) false [],
  .triangle (2,3,9) true [],
  .triangle (2,4,5) true [],
  .triangle (3,4,8) true [],
  .triangle (3,5,9) true [],
  .triangle (1,3,4) true [],
  .triangle (0,7,9) true [],
  .triangle (5,7,9) true []]

private def termsR7pmpmmpm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R7pmpmmpm.txt"

theorem rowR7pmpmmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR7pmpmmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR7pmpmmpm.map Factor.expr) termsR7pmpmmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR7pmpmmppm : List Factor := [
  .triangle (2,3,4) true [8,9],
  .ear .CDF_dmin,
  .spread (0,7,8,1) true 5 6 0 8 true (1457/250),
  .spread (0,7,8,1) true 5 6 7 1 true (1457/250),
  .quad (0,9,3,8) true [5],
  .quad (0,7,9,6) true [5],
  .quad (1,6,2,3) true [5,8,9],
  .quad (1,9,3,4) true [8],
  .quad (1,7,8,4) true [5],
  .quad (2,3,8,5) true [9],
  .ear .CDF_fmax,
  .ear .HCD_dmin,
  .drop 10 (0,1,8) [6],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [5,6],
  .drop 13 (0,2,9) [7],
  .triangle (2,3,8) true [9],
  .triangle (6,7,9) true [5],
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
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle (2,8,9) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,4,8) false [],
  .triangle (1,4,6) false [],
  .triangle (1,5,7) false [],
  .triangle (0,1,6) false [],
  .triangle (0,5,9) false [],
  .triangle (5,6,9) false [],
  .triangle (2,3,9) true [],
  .triangle (2,5,6) true [],
  .triangle (3,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (3,5,9) true [],
  .triangle (0,5,8) true [],
  .triangle (5,7,8) true [],
  .triangle (5,6,7) true []]

private def termsR7pmpmmppm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R7pmpmmppm.txt"

theorem rowR7pmpmmppm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR7pmpmmppm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR7pmpmmppm.map Factor.expr) termsR7pmpmmppm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR7pmpmmppp : List Factor := [
  .triangle (2,3,4) true [8,9],
  .triangle (0,1,8) false [6],
  .triangle (0,7,8) true [5],
  .triangle (1,3,5) false [8],
  .triangle (1,7,9) true [5],
  .triangle (6,7,8) true [5],
  .triangle (6,8,9) false [5],
  .spread (0,2,3,1) true 6 9 2 1 true (1457/250),
  .quad (0,9,3,1) true [5,6,8],
  .quad (0,7,5,1) true [6],
  .spread (0,7,8,1) true 5 6 7 1 true (1457/250),
  .quad (0,2,5,6) true [7],
  .triangle (0,2,8) true [5,7],
  .quad (0,9,3,8) true [5],
  .quad (0,7,8,6) true [5],
  .quad (0,7,9,8) true [5],
  .quad (1,5,2,3) true [8,9],
  .quad (1,6,7,2) true [5],
  .quad (1,6,2,9) true [5],
  .quad (1,7,2,8) true [5],
  .quad (1,7,2,9) true [5],
  .quad (1,9,3,4) true [8],
  .quad (1,5,9,3) true [8],
  .quad (6,7,9,8) true [5],
  .quad (1,7,8,4) true [5],
  .quad (1,6,7,8) true [5],
  .quad (2,4,6,7) true [5],
  .quad (2,8,6,7) true [5],
  .quad (4,6,7,8) true [5],
  .ear .CDF_dmin,
  .ear .CDF_fmax,
  .drop 10 (0,1,8) [6],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [5,6],
  .drop 13 (0,2,9) [7],
  .global .CAPZXQ,
  .affine 0,
  .affine 1,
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
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .global .M3,
  .global .M4,
  .triangle (2,4,8) false [],
  .triangle (2,8,9) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,4,8) false [],
  .triangle (1,5,7) false [],
  .triangle (0,1,6) false [],
  .triangle (0,8,9) false [],
  .triangle (0,6,8) false [],
  .triangle (5,6,8) false [],
  .triangle (2,3,9) true [],
  .triangle (2,5,6) true [],
  .triangle (2,6,7) true [],
  .triangle (3,4,8) true [],
  .triangle (3,6,9) true [],
  .triangle (4,5,8) true [],
  .triangle (1,3,4) true [],
  .triangle (1,5,9) true [],
  .triangle (0,2,7) true [],
  .triangle (0,7,9) true [],
  .triangle (0,5,8) true [],
  .triangle (0,5,6) true [],
  .triangle (5,7,8) true [],
  .triangle (5,6,9) true []]

private def termsR7pmpmmppp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R7pmpmmppp.txt"

theorem rowR7pmpmmppp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR7pmpmmppp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR7pmpmmppp.map Factor.expr) termsR7pmpmmppp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR7pmpmp : List Factor := [
  .triangle (2,3,4) true [8,9],
  .mesh (0,2,8,5,7,6) false 2,
  .quad (1,9,3,4) true [8],
  .ear .CDF_fmax,
  .drop 11 (0,2,8) [5,6,7],
  .quad (1,2,3,4) true [8,9],
  .drop 12 (0,1,9) [5,6],
  .triangle (0,8,9) false [5,6],
  .quad (0,2,9,8) true [5,6,7],
  .quad (0,5,8,4) true [6],
  .quad (1,5,3,4) true [8],
  .affine 0,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle (2,4,8) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,4,8) false [],
  .triangle (0,4,8) false [],
  .triangle (0,1,4) false [],
  .triangle (2,3,9) true [],
  .triangle (3,8,9) true [],
  .triangle (1,2,4) true [],
  .triangle (1,2,8) true [],
  .triangle (1,3,4) true []]

private def termsR7pmpmp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R7pmpmp.txt"

theorem rowR7pmpmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR7pmpmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR7pmpmp.map Factor.expr) termsR7pmpmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR7pmpp : List Factor := [
  .triangle (0,1,2) false [5,6,7],
  .triangle (1,3,4) true [8],
  .triangle (2,3,4) true [8,9],
  .ear .HDF1_dmax,
  .affine 31,
  .affine 36,
  .affine 7]

private def termsR7pmpp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R7pmpp.txt"

theorem rowR7pmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR7pmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR7pmpp.map Factor.expr) termsR7pmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.Pentagon
