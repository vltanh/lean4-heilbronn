module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
meta import Heilbronn.Common.DataReader

/-! The fixed polynomial rows for one root of the pentagon catalogue. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR2m : List Factor := [
  .quad (0,2,9,1) true [5,6,7],
  .triangle (0,1,8) false [5,6,9],
  .drop 10 (0,1,8) [5,6,9],
  .triangle (3,4,9) true [8],
  .quad (0,2,3,4) true [5,7,8],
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
  .affine 3,
  .affine 31,
  .affine 34,
  .affine 35,
  .affine 36,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 8,
  .affine 9,
  .triangle (2,5,9) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,5) false [],
  .triangle (1,8,9) false [],
  .triangle (0,4,5) false [],
  .triangle (0,5,8) false [],
  .triangle (2,3,8) true [],
  .triangle (2,3,9) true [],
  .triangle (3,4,8) true [],
  .triangle (3,4,9) true [],
  .triangle (3,8,9) true [],
  .triangle (4,5,8) true [],
  .triangle (1,2,4) true [],
  .triangle (1,2,9) true [],
  .triangle (1,3,4) true [],
  .triangle (0,8,9) true []]

private def termsR2m : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R2m.txt"

theorem rowR2m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2m.map Factor.expr) termsR2m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pmmm : List Factor := [
  .triangle (0,1,8) false [6,9],
  .triangle (0,1,9) false [6],
  .quad (0,2,3,9) true [5,7],
  .quad (0,2,8,9) true [5,7],
  .quad (1,7,2,8) true [5,9],
  .quad (1,7,2,9) true [5],
  .quad (1,7,5,8) true [9],
  .drop 10 (0,1,8) [6,9],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [6],
  .drop 13 (0,2,9) [5,7],
  .triangle (1,2,7) false [5],
  .triangle (2,7,8) false [5],
  .triangle (3,4,9) true [8],
  .spread (0,2,8,1) true 5 9 2 1 true (1457/250),
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 16,
  .affine 17,
  .affine 18,
  .affine 20,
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
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (0,1,7) false [],
  .triangle (0,5,7) false [],
  .triangle (5,7,8) false [],
  .triangle (2,3,4) true [],
  .triangle (3,4,8) true [],
  .triangle (1,2,9) true [],
  .triangle (1,5,9) true [],
  .triangle (0,2,8) true [],
  .triangle (0,2,5) true [],
  .triangle (0,3,8) true [],
  .triangle (0,3,9) true [],
  .triangle (0,5,8) true []]

private def termsR2pmmm : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R2pmmm.txt"

theorem rowR2pmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pmmm.map Factor.expr) termsR2pmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pmmp : List Factor := [
  .triangle (0,2,9) true [5,7],
  .drop 10 (0,1,8) [6,9],
  .quad (1,7,3,4) true [5,8,9],
  .drop 11 (0,2,8) [5,7],
  .drop 12 (0,1,9) [6],
  .drop 13 (0,2,9) [5,7],
  .triangle (0,7,8) true [5],
  .triangle (1,2,6) false [5],
  .triangle (1,7,8) true [5,9],
  .triangle (3,4,9) true [8],
  .quad (1,5,3,4) true [8,9],
  .affine 1,
  .affine 10,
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
  .triangle (2,7,8) false [],
  .triangle (3,7,8) false [],
  .triangle (3,5,8) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (0,4,5) false [],
  .triangle (0,5,7) false [],
  .triangle (0,6,9) false [],
  .triangle (2,3,4) true [],
  .triangle (2,3,8) true [],
  .triangle (2,3,7) true [],
  .triangle (2,5,6) true [],
  .triangle (3,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (3,5,7) true [],
  .triangle (1,2,9) true [],
  .triangle (0,2,7) true [],
  .triangle (0,3,8) true [],
  .triangle (0,5,8) true [],
  .triangle (5,7,8) true []]

private def termsR2pmmp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R2pmmp.txt"

theorem rowR2pmmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pmmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pmmp.map Factor.expr) termsR2pmmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pmp : List Factor := [
  .mesh (0,2,9,5,7,6) false 2,
  .drop 10 (0,1,8) [6,9],
  .quad (0,2,8,9) true [5,6,7],
  .quad (1,5,2,8) true [9],
  .quad (1,6,2,8) true [5,9],
  .drop 11 (0,2,8) [5,7],
  .drop 13 (0,2,9) [5,6,7],
  .triangle (0,2,9) true [5,6,7],
  .triangle (0,3,9) true [6],
  .triangle (1,2,8) true [9],
  .triangle (3,4,9) true [8],
  .spread (0,2,8,1) true 5 9 0 8 true (1457/250),
  .quad (0,2,5,6) true [7],
  .affine 1,
  .affine 10,
  .affine 14,
  .affine 20,
  .affine 22,
  .affine 23,
  .affine 24,
  .affine 25,
  .affine 26,
  .affine 3,
  .affine 30,
  .affine 36,
  .affine 37,
  .affine 4,
  .affine 5,
  .affine 6,
  .affine 7,
  .affine 9,
  .triangle (2,5,8) false [],
  .triangle (2,5,9) false [],
  .triangle (3,5,9) false [],
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,8) false [],
  .triangle (1,8,9) false [],
  .triangle (2,3,4) true [],
  .triangle (2,3,8) true [],
  .triangle (2,8,9) true [],
  .triangle (2,5,6) true [],
  .triangle (3,4,8) true [],
  .triangle (3,8,9) true [],
  .triangle (1,2,9) true [],
  .triangle (1,5,9) true [],
  .triangle (0,6,9) true [],
  .triangle (5,8,9) true []]

private def termsR2pmp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R2pmp.txt"

theorem rowR2pmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pmp.map Factor.expr) termsR2pmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pp : List Factor := [
  .quad (0,2,9,1) true [5,6,7],
  .mesh (0,2,8,5,7,6) false 1,
  .triangle (1,2,8) true [9],
  .triangle (3,4,9) true [8],
  .quad (0,6,8,1) true [9],
  .quad (0,2,3,8) true [5,6,7],
  .quad (0,2,5,6) true [7],
  .quad (1,6,2,4) true [5],
  .quad (1,5,2,8) true [9],
  .spread (1,6,2,8) true 5 9 6 8 true (1457/250),
  .quad (1,5,3,4) true [8,9],
  .mesh (0,2,8,5,7,6) false 2,
  .mesh (0,2,9,5,7,6) false 1,
  .drop 10 (0,1,8) [9],
  .drop 11 (0,2,8) [5,6,7],
  .drop 13 (0,2,9) [5,6,7],
  .drop 13 (0,2,9) [5,6],
  .triangle (0,2,6) true [7],
  .triangle (0,5,8) true [6],
  .global .EF,
  .affine 0,
  .affine 1,
  .affine 10,
  .affine 11,
  .affine 13,
  .affine 14,
  .affine 15,
  .affine 20,
  .affine 21,
  .affine 22,
  .affine 23,
  .affine 24,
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
  .global .M1,
  .triangle (4,8,9) false [],
  .triangle (1,2,5) false [],
  .triangle (1,4,8) false [],
  .triangle (1,4,9) false [],
  .triangle (1,8,9) false [],
  .triangle (2,3,4) true [],
  .triangle (2,3,9) true [],
  .triangle (2,8,9) true [],
  .triangle (2,5,6) true [],
  .triangle (3,4,8) true [],
  .triangle (1,2,9) true [],
  .triangle (0,8,9) true [],
  .triangle (0,6,8) true []]

private def termsR2pp : List (ℤ × List ℕ) :=
  term_rows% "../../../Data/Pentagon/R2pp.txt"

theorem rowR2pp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pp.map Factor.expr) termsR2pp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.Pentagon
