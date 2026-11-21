module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR8m : List Factor := [
  .triangle (0,1,2) false [5,6,7],
  .triangle (0,1,8) false [5,6],
  .quad (1,5,9,4) true [8],
  .quad (2,3,4,5) true [8,9],
  .drop 10 (0,1,8) [5,6],
  .quad (1,2,3,4) true [8,9],
  .drop 12 (0,1,9) [5,6],
  .triangle (0,4,8) false [5],
  .triangle (0,4,9) false [5,8],
  .triangle (1,4,9) false [8],
  .triangle (2,3,8) true [9],
  .quad (0,8,4,1) true [5,6],
  .affine 0,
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
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .triangle (2,8,9) false [],
  .triangle (1,8,9) false [],
  .triangle (0,5,8) false [],
  .triangle (2,3,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (4,8,9) true [],
  .triangle (1,2,8) true [],
  .triangle (1,3,4) true [],
  .triangle (0,2,9) true []]

private def termsR8m : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8m.txt"

theorem rowR8m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8m.map Factor.expr) termsR8m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmm : List Factor := [
  .triangle (0,2,8) true [5,7],
  .triangle (0,1,9) false [5,6],
  .quad (2,3,8,5) true [9],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [5,6],
  .triangle (2,3,8) true [9],
  .triangle (3,4,5) true [9],
  .triangle (3,5,8) false [9],
  .quad (0,2,3,4) true [5,7,9],
  .quad (0,2,9,5) true [7],
  .quad (2,3,4,8) true [9],
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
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
  .global .M3,
  .triangle (2,8,9) false [],
  .triangle (3,5,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (0,4,5) false [],
  .triangle (0,5,9) false [],
  .triangle (3,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (4,8,9) true [],
  .triangle (4,5,9) true [],
  .triangle (1,5,9) true [],
  .triangle (0,4,8) true []]

private def termsR8pmmm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmm.txt"

theorem rowR8pmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmm.map Factor.expr) termsR8pmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmpmmm : List Factor := [
  .triangle (0,1,2) false [5,6,7],
  .triangle (0,2,8) true [5,7],
  .ear .CDF1_fmax,
  .ear .HCD_dmin,
  .triangle (0,1,4) false [6,8],
  .triangle (2,3,4) true [9],
  .drop 11 (0,2,8) [5,7],
  .quad (1,9,3,4) true [8],
  .affine 1,
  .affine 2,
  .affine 21,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 29,
  .affine 30,
  .affine 31,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .triangle (2,4,9) false [],
  .triangle (1,3,8) false [],
  .triangle (1,8,9) false [],
  .triangle (2,3,9) true [],
  .triangle (0,2,9) true [],
  .triangle (0,4,8) true []]

private def termsR8pmmpmmm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmpmmm.txt"

theorem rowR8pmmpmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmpmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmpmmm.map Factor.expr) termsR8pmmpmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmpmmp : List Factor := [
  .mesh (0,2,8,5,7,6) false 2,
  .ear .CDF1_fmax,
  .ear .HCD_dmin,
  .drop 11 (0,2,8) [5,6,7],
  .drop 11 (0,2,8) [5,6],
  .drop 12 (0,1,9) [5,6],
  .triangle (0,8,9) false [5,6],
  .quad (0,2,9,5) true [7],
  .quad (0,2,9,8) true [5,6,7],
  .quad (1,9,3,4) true [8],
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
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
  .affine 36,
  .affine 37,
  .affine 5,
  .affine 6,
  .affine 7,
  .triangle (2,4,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (0,3,9) false [],
  .triangle (0,5,9) false [],
  .triangle (2,3,9) true [],
  .triangle (2,4,8) true [],
  .triangle (3,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (1,2,8) true [],
  .triangle (1,3,4) true [],
  .triangle (1,5,8) true [],
  .triangle (0,4,8) true []]

private def termsR8pmmpmmp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmpmmp.txt"

theorem rowR8pmmpmmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmpmmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmpmmp.map Factor.expr) termsR8pmmpmmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmpmpmpmm : List Factor := [
  .ear .HCD_dmin,
  .ear .HCF_fmin,
  .spread (0,2,9,6) true 5 7 0 9 false (1457/250),
  .spread (0,2,9,6) true 5 7 2 6 true (1457/250),
  .quad (0,9,3,4) true [5],
  .quad (0,9,4,8) true [5],
  .quad (1,7,2,9) true [5],
  .quad (1,9,3,4) true [8],
  .quad (1,6,9,3) true [8],
  .quad (2,9,6,7) true [5],
  .quad (2,9,8,6) true [5],
  .quad (2,9,8,7) true [5],
  .drop 10 (0,1,8) [6],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [5,6],
  .drop 13 (0,2,9) [7],
  .triangle (1,3,9) false [8],
  .triangle (1,4,7) false [8],
  .triangle (2,6,8) false [5],
  .triangle (2,6,9) false [5],
  .global .CAPZXQ,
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
  .affine 8,
  .affine 9,
  .global .M5,
  .triangle (2,8,9) false [],
  .triangle (2,5,9) false [],
  .triangle (4,7,8) false [],
  .triangle (4,5,8) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,8,9) false [],
  .triangle (0,1,6) false [],
  .triangle (0,5,9) false [],
  .triangle (0,6,8) false [],
  .triangle (5,7,8) false [],
  .triangle (5,6,9) false [],
  .triangle (2,4,9) true [],
  .triangle (2,5,6) true [],
  .triangle (3,4,8) true [],
  .triangle (3,4,9) true [],
  .triangle (3,8,9) true [],
  .triangle (3,5,9) true [],
  .triangle (4,8,9) true [],
  .triangle (1,3,4) true [],
  .triangle (1,5,9) true [],
  .triangle (1,6,7) true [],
  .triangle (0,7,9) true [],
  .triangle (5,7,9) true []]

private def termsR8pmmpmpmpmm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmpmpmpmm.txt"

theorem rowR8pmmpmpmpmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmpmpmpmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmpmpmpmm.map Factor.expr) termsR8pmmpmpmpmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmpmpmpmp : List Factor := [
  .triangle (0,8,9) false [5],
  .ear .HCF_fmin,
  .drop 10 (0,1,8) [6],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [5,6],
  .drop 13 (0,2,9) [7],
  .quad (0,9,3,4) true [5],
  .quad (0,9,3,8) true [5],
  .quad (0,7,9,8) true [5],
  .quad (1,6,2,9) true [5],
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 12,
  .affine 14,
  .affine 15,
  .affine 16,
  .affine 17,
  .affine 18,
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
  .affine 31,
  .affine 32,
  .affine 33,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 7,
  .affine 9,
  .global .M5,
  .triangle (2,8,9) false [],
  .triangle (2,5,8) false [],
  .triangle (4,5,8) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (0,4,5) false [],
  .triangle (0,5,9) false [],
  .triangle (0,6,8) false [],
  .triangle (0,6,9) false [],
  .triangle (5,8,9) false [],
  .triangle (5,7,8) false [],
  .triangle (2,3,9) true [],
  .triangle (2,4,9) true [],
  .triangle (2,5,7) true [],
  .triangle (2,5,6) true [],
  .triangle (2,6,7) true [],
  .triangle (3,4,8) true [],
  .triangle (3,5,9) true [],
  .triangle (1,2,9) true [],
  .triangle (1,5,9) true [],
  .triangle (1,6,8) true [],
  .triangle (1,6,9) true [],
  .triangle (0,2,8) true [],
  .triangle (0,2,6) true [],
  .triangle (0,7,9) true [],
  .triangle (0,5,8) true [],
  .triangle (5,6,9) true []]

private def termsR8pmmpmpmpmp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmpmpmpmp.txt"

theorem rowR8pmmpmpmpmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmpmpmpmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmpmpmpmp.map Factor.expr) termsR8pmmpmpmpmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmpmpmpp : List Factor := [
  .ear .HCD_dmin,
  .ear .HCF_fmin,
  .quad (0,9,3,4) true [5],
  .quad (2,3,4,8) true [9],
  .drop 10 (0,1,8) [6],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [5,6],
  .drop 13 (0,2,9) [7],
  .triangle (1,2,7) false [5],
  .triangle (1,3,7) false [5,8],
  .triangle (1,7,8) true [5],
  .spread (0,7,8,1) true 5 6 0 8 true (1457/250),
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 28,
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
  .affine 9,
  .triangle (2,8,9) false [],
  .triangle (2,5,9) false [],
  .triangle (4,5,8) false [],
  .triangle (1,2,5) false [],
  .triangle (1,3,8) false [],
  .triangle (1,8,9) false [],
  .triangle (1,5,7) false [],
  .triangle (0,4,5) false [],
  .triangle (0,6,8) false [],
  .triangle (2,3,4) true [],
  .triangle (2,4,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,4,9) true [],
  .triangle (3,4,7) true [],
  .triangle (3,5,9) true [],
  .triangle (1,5,8) true [],
  .triangle (0,2,7) true [],
  .triangle (0,4,8) true [],
  .triangle (0,5,8) true [],
  .triangle (5,7,8) true []]

private def termsR8pmmpmpmpp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmpmpmpp.txt"

theorem rowR8pmmpmpmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmpmpmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmpmpmpp.map Factor.expr) termsR8pmmpmpmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmpmpp : List Factor := [
  .ear .HCF_fmin,
  .drop 11 (0,2,8) [5,6,7],
  .drop 11 (0,2,8) [5,6],
  .drop 12 (0,1,9) [5,6],
  .ear .HCD_dmin,
  .triangle (0,8,9) false [5,6],
  .quad (0,2,9,8) true [5,6,7],
  .affine 1,
  .affine 20,
  .affine 21,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .triangle (1,3,8) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (2,3,4) true [],
  .triangle (2,3,9) true [],
  .triangle (2,4,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,4,9) true [],
  .triangle (1,3,4) true []]

private def termsR8pmmpmpp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmpmpp.txt"

theorem rowR8pmmpmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmpmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmpmpp.map Factor.expr) termsR8pmmpmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmppm : List Factor := [
  .triangle (1,3,4) true [8],
  .triangle (2,3,4) true [9],
  .quad (1,9,3,4) true [8],
  .quad (2,3,4,8) true [9],
  .ear .HDF1_dmax,
  .triangle (0,1,2) false [5,6,7],
  .ear .CDF1_fmax,
  .drop 11 (0,2,8) [5,7],
  .quad (0,5,4,1) true [6,8],
  .quad (0,2,9,5) true [7],
  .drop 12 (0,1,9) [5,6],
  .spread (1,2,3,4) true 8 9 1 3 false (6),
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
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
  .triangle (2,4,9) false [],
  .triangle (4,5,8) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,8) false [],
  .triangle (0,3,9) false [],
  .triangle (0,5,9) false [],
  .triangle (2,3,9) true [],
  .triangle (3,4,9) true [],
  .triangle (3,5,9) true [],
  .triangle (1,3,8) true [],
  .triangle (0,4,8) true []]

private def termsR8pmmppm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmppm.txt"

theorem rowR8pmmppm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmppm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmppm.map Factor.expr) termsR8pmmppm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmpppmp : List Factor := [
  .triangle (0,1,2) false [5,6,7],
  .triangle (0,1,8) false [6],
  .triangle (0,1,9) false [5,6],
  .ear .HDF1_dmax,
  .drop 10 (0,1,8) [6],
  .ear .HCF_fmin,
  .triangle (0,1,4) false [6,8],
  .drop 11 (0,2,8) [5,7],
  .triangle (0,2,3) true [7,9],
  .quad (2,3,4,8) true [9],
  .affine 0,
  .affine 20,
  .affine 22,
  .affine 25,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 37,
  .affine 4,
  .affine 6,
  .affine 7,
  .triangle (2,8,9) false [],
  .triangle (1,4,8) false [],
  .triangle (0,3,9) false [],
  .triangle (2,4,9) true [],
  .triangle (1,3,8) true []]

private def termsR8pmmpppmp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmpppmp.txt"

theorem rowR8pmmpppmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmpppmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmpppmp.map Factor.expr) termsR8pmmpppmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmmpppp : List Factor := [
  .mesh (0,2,8,5,7,6) false 2,
  .ear .HDF1_dmax,
  .ear .HCF_fmin,
  .drop 11 (0,2,8) [5,6,7],
  .triangle (0,8,9) false [5,6],
  .triangle (2,3,5) true [9],
  .triangle (2,4,8) true [9],
  .quad (0,2,9,5) true [7],
  .quad (0,2,9,8) true [5,6,7],
  .quad (2,3,4,8) true [9],
  .affine 1,
  .affine 10,
  .affine 11,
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
  .affine 34,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 7,
  .affine 9,
  .triangle (2,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,8) false [],
  .triangle (2,3,4) true [],
  .triangle (2,3,9) true [],
  .triangle (2,4,8) true [],
  .triangle (2,4,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,5,9) true [],
  .triangle (4,8,9) true [],
  .triangle (1,2,9) true [],
  .triangle (1,3,8) true [],
  .triangle (0,4,8) true []]

private def termsR8pmmpppp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmmpppp.txt"

theorem rowR8pmmpppp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmmpppp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmmpppp.map Factor.expr) termsR8pmmpppp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pmp : List Factor := [
  .triangle (0,2,8) true [5,7],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [5,6],
  .triangle (0,4,9) false [5,8],
  .triangle (1,4,9) false [8],
  .triangle (4,5,9) true [8],
  .quad (1,5,9,4) true [8],
  .quad (2,3,4,5) true [8,9],
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 25,
  .affine 26,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .global .M3,
  .triangle (2,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,8,9) false [],
  .triangle (0,5,9) false [],
  .triangle (2,3,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,4,9) true [],
  .triangle (3,8,9) true [],
  .triangle (4,8,9) true [],
  .triangle (4,5,8) true [],
  .triangle (1,3,4) true [],
  .triangle (0,5,8) true []]

private def termsR8pmp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pmp.txt"

theorem rowR8pmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pmp.map Factor.expr) termsR8pmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR8pp : List Factor := [
  .triangle (0,1,2) false [5,6,7],
  .triangle (0,2,9) true [5,7],
  .drop 11 (0,2,8) [5,7],
  .drop 13 (0,2,9) [5,7],
  .triangle (1,4,9) false [8],
  .triangle (2,3,8) true [9],
  .affine 0,
  .affine 1,
  .affine 2,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 27,
  .affine 29,
  .affine 3,
  .affine 30,
  .affine 31,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .triangle (2,8,9) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (2,3,4) true [],
  .triangle (2,3,8) true [],
  .triangle (2,3,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,4,9) true [],
  .triangle (3,8,9) true [],
  .triangle (1,2,3) true [],
  .triangle (1,2,4) true [],
  .triangle (1,2,8) true [],
  .triangle (0,3,9) true []]

private def termsR8pp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R8pp.txt"

theorem rowR8pp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR8pp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR8pp.map Factor.expr) termsR8pp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.Pentagon
