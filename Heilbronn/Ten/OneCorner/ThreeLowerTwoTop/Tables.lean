module

public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Factors
meta import Heilbronn.Common.DataReader

/-! The ten polynomial rows from the three-lower, two-top case. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open Pentagon

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsR2mp : List TopFactor := [
  .top true false 8 [9],
  .common (.drop 12 (0,1,9) [6]),
  .common (.drop 10 (0,1,8) [5,6,9]),
  .top false false 8 [9],
  .top false false 9 [],
  .top true false 9 [],
  .common (.triangle (0,2,9) true [5,7]),
  .common (.triangle (0,8,9) true [5]),
  .common (.triangle (3,4,8) false [9]),
  .common (.quad (0,2,3,1) true [5,6,7]),
  .common (.quad (0,8,4,1) true [5,6,9]),
  .common (.drop 13 (0,2,9) [5,7]),
  .common (.quad (2,3,8,4) true [9]),
  .common (.mesh (0,1,8,9,6,5) true 2),
  .common (.affine 3),
  .common (.affine 29),
  .common (.affine 4),
  .common (.affine 20),
  .common (.affine 5),
  .common (.affine 6),
  .common (.affine 1),
  .common (.affine 11),
  .common (.affine 2),
  .common (.affine 23),
  .common (.affine 25),
  .common (.affine 21),
  .common (.affine 36),
  .common (.affine 22),
  .common (.affine 34),
  .common (.affine 35),
  .common (.affine 27),
  .common (.affine 30),
  .common (.affine 37),
  .common (.affine 16),
  .common (.affine 7),
  .common (.affine 8),
  .common (.global .M3),
  .common (.triangle (2,4,8) false []),
  .common (.triangle (2,4,9) false []),
  .common (.triangle (3,4,9) false []),
  .common (.affine 0),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (1,4,9) false []),
  .common (.triangle (1,8,9) false []),
  .common (.affine 31),
  .common (.triangle (0,1,8) false []),
  .common (.triangle (0,5,8) false []),
  .common (.affine 26),
  .common (.triangle (2,3,8) true []),
  .common (.affine 24),
  .common (.triangle (2,3,7) true []),
  .common (.triangle (0,5,9) true [])]

private def termsR2mp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R2mp.txt"

theorem rowR2mp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2mp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2mp.map TopFactor.expr) termsR2mp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pmmm : List TopFactor := [
  .common (.drop 10 (0,1,8) [6,9]),
  .common (.drop 11 (0,2,8) [5,7]),
  .common (.drop 13 (0,2,9) [5,7]),
  .top false false 8 [9],
  .top true false 8 [9],
  .common (.triangle (0,1,7) false [6]),
  .common (.triangle (0,1,8) false [6,9]),
  .common (.triangle (0,2,5) true [7]),
  .common (.triangle (1,2,7) false [5]),
  .common (.triangle (3,4,8) false [9]),
  .common (.quad (0,2,3,1) true [5,6,7]),
  .common (.quad (0,7,4,1) true [6]),
  .common (.quad (0,8,4,1) true [6,9]),
  .common (.quad (1,7,2,4) true [5]),
  .common (.quad (1,3,8,4) true [9]),
  .common (.quad (2,3,8,7) true [5]),
  .common (.spread (2,8,4,7) true 5 9 2 4 false (1457/250)),
  .common (.spread (2,8,4,7) true 5 9 8 7 false (1457/250)),
  .common (.quad (2,8,9,7) true [5]),
  .common (.quad (4,7,5,8) true [9]),
  .common (.affine 1),
  .common (.affine 33),
  .common (.affine 10),
  .common (.affine 6),
  .common (.affine 23),
  .common (.affine 0),
  .common (.affine 11),
  .common (.affine 4),
  .common (.affine 7),
  .common (.affine 17),
  .common (.affine 18),
  .common (.affine 29),
  .common (.affine 22),
  .common (.affine 3),
  .common (.affine 9),
  .common (.affine 16),
  .common (.affine 35),
  .common (.affine 31),
  .common (.affine 21),
  .common (.affine 30),
  .common (.affine 28),
  .common (.affine 34),
  .common (.affine 36),
  .common (.affine 20),
  .common (.affine 8),
  .common (.triangle (2,4,9) false []),
  .common (.triangle (3,4,9) false []),
  .common (.triangle (4,8,9) false []),
  .common (.triangle (4,5,7) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (1,4,9) false []),
  .common (.triangle (1,8,9) false []),
  .common (.triangle (0,1,4) false []),
  .common (.triangle (0,1,7) false []),
  .common (.triangle (0,5,7) false []),
  .common (.affine 37),
  .common (.triangle (5,7,8) false []),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (2,4,5) true []),
  .common (.triangle (0,8,9) true []),
  .common (.triangle (0,5,8) true [])]

private def termsR2pmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R2pmmm.txt"

theorem rowR2pmmm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pmmm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pmmm.map TopFactor.expr) termsR2pmmm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pmmpm : List TopFactor := [
  .top false false 9 [],
  .common (.drop 13 (0,2,9) [5,7]),
  .common (.drop 10 (0,1,8) [6,9]),
  .common (.drop 12 (0,1,9) [6]),
  .top true false 8 [9],
  .common (.drop 11 (0,2,8) [5,7]),
  .top true false 9 [],
  .top false false 8 [9],
  .top false true 9 [],
  .common (.triangle (0,1,7) false [6]),
  .common (.triangle (0,2,8) true [5,7]),
  .common (.triangle (0,2,9) true [5,7]),
  .common (.triangle (0,7,8) true [5]),
  .common (.triangle (1,2,7) false [5]),
  .common (.triangle (2,7,9) false [5]),
  .common (.triangle (4,7,8) true [5,9]),
  .common (.triangle (7,8,9) true [5]),
  .common (.quad (0,2,3,1) true [5,6,7]),
  .common (.quad (0,2,4,1) true [5,6,7]),
  .common (.quad (0,7,4,1) true [6]),
  .common (.quad (0,9,4,1) true [6]),
  .common (.quad (0,7,5,1) true [6]),
  .common (.quad (0,5,8,1) true [6,9]),
  .common (.quad (2,8,4,7) true [5,9]),
  .common (.quad (2,9,4,7) true [5]),
  .common (.affine 6),
  .common (.affine 1),
  .common (.affine 11),
  .common (.affine 29),
  .common (.affine 21),
  .common (.affine 27),
  .common (.affine 34),
  .common (.affine 3),
  .common (.affine 33),
  .common (.affine 23),
  .common (.affine 18),
  .common (.affine 0),
  .common (.affine 22),
  .common (.affine 25),
  .common (.affine 35),
  .common (.affine 4),
  .common (.affine 8),
  .common (.affine 16),
  .common (.affine 20),
  .common (.affine 26),
  .common (.affine 37),
  .common (.affine 31),
  .common (.affine 2),
  .common (.affine 30),
  .common (.affine 24),
  .common (.affine 28),
  .common (.affine 36),
  .common (.affine 19),
  .common (.affine 5),
  .common (.affine 7),
  .common (.affine 9),
  .common (.triangle (2,4,9) false []),
  .common (.triangle (3,4,9) false []),
  .common (.triangle (4,8,9) false []),
  .common (.affine 10),
  .common (.triangle (4,5,7) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (1,4,9) false []),
  .common (.triangle (1,8,9) false []),
  .common (.affine 17),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (5,7,9) false []),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (2,5,7) true []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (0,8,9) true []),
  .common (.triangle (0,5,8) true []),
  .common (.triangle (5,8,9) true []),
  .common (.triangle (5,7,8) true [])]

private def termsR2pmmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R2pmmpm.txt"

theorem rowR2pmmpm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pmmpm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pmmpm.map TopFactor.expr) termsR2pmmpm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pmmpp : List TopFactor := [
  .common (.drop 10 (0,1,8) [6,9]),
  .top false false 9 [],
  .top true false 9 [],
  .common (.drop 12 (0,1,9) [6]),
  .common (.drop 13 (0,2,9) [5,7]),
  .top true false 8 [9],
  .top false false 8 [9],
  .common (.triangle (0,1,3) false [6]),
  .common (.drop 11 (0,2,8) [5,7]),
  .common (.triangle (0,2,4) true [5,7]),
  .top false true 8 [9],
  .common (.quad (0,7,8,9) true [5]),
  .common (.quad (1,6,7,2) true [5]),
  .common (.quad (1,3,8,4) true [9]),
  .common (.affine 29),
  .common (.affine 23),
  .common (.affine 11),
  .common (.affine 18),
  .common (.affine 21),
  .common (.affine 0),
  .common (.affine 17),
  .common (.affine 34),
  .common (.affine 1),
  .common (.affine 12),
  .common (.affine 15),
  .common (.affine 27),
  .common (.affine 33),
  .common (.affine 35),
  .common (.affine 25),
  .common (.affine 28),
  .common (.affine 3),
  .common (.affine 4),
  .common (.affine 8),
  .common (.affine 6),
  .common (.affine 14),
  .common (.affine 10),
  .common (.affine 16),
  .common (.affine 2),
  .common (.affine 9),
  .common (.global .M2),
  .common (.global .M3),
  .common (.global .M4),
  .common (.triangle (3,4,9) false []),
  .common (.triangle (4,8,9) false []),
  .common (.triangle (1,2,5) false []),
  .common (.affine 20),
  .common (.affine 22),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (1,4,9) false []),
  .common (.triangle (1,4,6) false []),
  .common (.triangle (1,8,9) false []),
  .common (.triangle (1,5,7) false []),
  .common (.affine 26),
  .common (.affine 31),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (2,3,8) true []),
  .common (.affine 30),
  .common (.affine 7),
  .common (.triangle (2,6,7) true []),
  .common (.affine 19),
  .common (.triangle (3,8,9) true []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (0,8,9) true []),
  .common (.triangle (0,5,8) true []),
  .common (.triangle (0,5,9) true []),
  .common (.triangle (5,8,9) true []),
  .common (.affine 36),
  .common (.triangle (5,7,9) true []),
  .common (.triangle (5,6,7) true [])]

private def termsR2pmmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R2pmmpp.txt"

theorem rowR2pmmpp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pmmpp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pmmpp.map TopFactor.expr) termsR2pmmpp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pmp : List TopFactor := [
  .top false false 9 [],
  .common (.drop 13 (0,2,9) [5,6,7]),
  .top true false 8 [9],
  .common (.triangle (0,8,9) true [6]),
  .common (.mesh (0,2,9,5,7,6) false 2),
  .common (.affine 1),
  .common (.affine 13),
  .common (.affine 0),
  .common (.affine 36),
  .common (.affine 37),
  .common (.affine 6),
  .common (.affine 22),
  .common (.affine 9),
  .common (.affine 26),
  .common (.affine 21),
  .common (.affine 23),
  .common (.affine 27),
  .common (.affine 3),
  .common (.global .M1),
  .common (.triangle (2,4,9) false []),
  .common (.affine 10),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,4,8) false []),
  .common (.affine 25),
  .common (.affine 29),
  .common (.triangle (1,4,9) false []),
  .common (.affine 20),
  .common (.triangle (1,8,9) false []),
  .common (.affine 31),
  .common (.affine 7),
  .common (.triangle (0,1,4) false []),
  .common (.triangle (0,6,8) false []),
  .common (.affine 24),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (1,2,4) true []),
  .common (.triangle (0,6,9) true [])]

private def termsR2pmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R2pmp.txt"

theorem rowR2pmp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pmp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pmp.map TopFactor.expr) termsR2pmp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR2pp : List TopFactor := [
  .common (.drop 10 (0,1,8) [9]),
  .common (.drop 13 (0,2,9) [5,6,7]),
  .common (.triangle (0,2,8) true [5,6,7]),
  .common (.triangle (1,2,8) true [9]),
  .common (.quad (0,2,4,1) true [5,6,7]),
  .common (.quad (0,8,4,1) true [9]),
  .common (.quad (0,2,9,4) true [5,6,7]),
  .common (.quad (0,2,5,6) true [7]),
  .common (.quad (0,2,8,9) true [5,6,7]),
  .common (.spread (0,5,8,4) true 6 9 5 4 false (1457/250)),
  .common (.quad (0,6,8,4) true [9]),
  .common (.quad (1,6,2,4) true [5]),
  .common (.drop 11 (0,2,8) [5,6,7]),
  .common (.quad (1,2,8,4) true [9]),
  .common (.quad (1,5,2,8) true [9]),
  .common (.quad (1,5,8,4) true [9]),
  .common (.mesh (0,2,8,5,7,6) false 1),
  .common (.mesh (0,2,8,5,7,6) false 2),
  .common (.mesh (0,2,9,5,7,6) false 2),
  .common (.affine 0),
  .common (.affine 14),
  .common (.affine 29),
  .common (.affine 9),
  .common (.affine 15),
  .common (.affine 6),
  .common (.affine 10),
  .common (.affine 1),
  .common (.affine 23),
  .common (.affine 20),
  .common (.affine 22),
  .common (.affine 36),
  .common (.affine 21),
  .common (.affine 26),
  .common (.affine 31),
  .common (.affine 3),
  .common (.global .M1),
  .common (.affine 7),
  .common (.triangle (2,4,9) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (1,4,9) false []),
  .common (.triangle (1,8,9) false []),
  .common (.triangle (0,4,6) false []),
  .common (.triangle (0,1,4) false []),
  .common (.triangle (2,4,5) true []),
  .common (.triangle (4,5,9) true []),
  .common (.triangle (1,2,4) true []),
  .common (.affine 13),
  .common (.triangle (0,6,8) true []),
  .common (.affine 35),
  .common (.affine 37)]

private def termsR2pp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R2pp.txt"

theorem rowR2pp_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR2pp, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR2pp.map TopFactor.expr) termsR2pp (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR5m : List TopFactor := [
  .top true false 9 [],
  .common (.drop 12 (0,1,9) [5,6]),
  .top false false 8 [9],
  .top true false 8 [9],
  .common (.drop 10 (0,1,8) [5,6]),
  .common (.triangle (0,1,9) false [5,6]),
  .common (.triangle (3,4,8) false [9]),
  .common (.spread (0,2,8,1) true 5 9 0 8 true (1457/250)),
  .common (.spread (0,2,8,1) true 5 9 2 1 false (1457/250)),
  .common (.spread (0,2,8,1) true 6 9 2 1 false (1457/250)),
  .common (.spread (0,2,8,1) true 6 9 2 1 true (1457/250)),
  .common (.quad (0,3,4,1) true [5,6]),
  .common (.quad (0,2,8,5) true [7,9]),
  .common (.quad (1,5,2,8) true [9]),
  .common (.quad (1,7,3,4) true [5]),
  .common (.affine 34),
  .common (.affine 23),
  .common (.affine 29),
  .common (.affine 30),
  .common (.affine 35),
  .common (.affine 5),
  .common (.affine 6),
  .common (.affine 4),
  .common (.global .CAPCDY),
  .common (.affine 21),
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 25),
  .common (.affine 37),
  .common (.affine 2),
  .common (.affine 20),
  .common (.affine 11),
  .common (.affine 28),
  .common (.affine 18),
  .common (.affine 24),
  .common (.affine 22),
  .common (.affine 27),
  .common (.affine 26),
  .common (.affine 36),
  .common (.affine 3),
  .common (.affine 16),
  .common (.affine 9),
  .common (.global .M3),
  .common (.global .M4),
  .common (.triangle (3,4,9) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (0,1,7) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (0,8,9) false []),
  .common (.triangle (0,5,8) false []),
  .common (.affine 31),
  .common (.triangle (0,5,9) false []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (5,8,9) false []),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (2,3,9) true []),
  .common (.triangle (2,3,7) true []),
  .common (.triangle (2,8,9) true []),
  .common (.triangle (3,8,9) true []),
  .common (.triangle (1,3,4) true []),
  .common (.triangle (0,3,5) true []),
  .common (.triangle (5,6,7) true [])]

private def termsR5m : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R5m.txt"

theorem rowR5m_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR5m, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR5m.map TopFactor.expr) termsR5m (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR5pm : List TopFactor := [
  .top true false 8 [9],
  .common (.drop 12 (0,1,9) [5,6]),
  .common (.drop 13 (0,2,9) [7]),
  .top true false 9 [],
  .top false false 8 [9],
  .common (.drop 11 (0,2,8) [5,7,9]),
  .top false false 9 [],
  .common (.triangle (0,2,4) true [5,7]),
  .common (.triangle (0,1,2) false [5,6,7]),
  .common (.triangle (0,1,9) false [5,6]),
  .common (.triangle (0,2,8) true [5,7,9]),
  .common (.triangle (0,3,8) true [5,9]),
  .common (.triangle (0,8,9) false [5]),
  .common (.triangle (3,4,8) false [9]),
  .common (.quad (0,2,3,1) true [5,6,7]),
  .common (.quad (0,2,4,1) true [5,6,7]),
  .common (.quad (0,2,3,8) true [5,7,9]),
  .common (.quad (2,3,8,4) true [9]),
  .common (.affine 6),
  .common (.affine 21),
  .common (.affine 29),
  .common (.affine 3),
  .common (.affine 34),
  .common (.affine 1),
  .common (.affine 4),
  .common (.affine 0),
  .common (.affine 11),
  .common (.affine 20),
  .common (.affine 25),
  .common (.affine 35),
  .common (.affine 27),
  .common (.affine 23),
  .common (.affine 26),
  .common (.affine 2),
  .common (.affine 36),
  .common (.affine 31),
  .common (.affine 30),
  .common (.affine 37),
  .common (.affine 24),
  .common (.affine 8),
  .common (.global .M3),
  .common (.triangle (3,4,9) false []),
  .common (.triangle (3,5,9) false []),
  .common (.triangle (1,2,5) false []),
  .common (.affine 5),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (0,5,9) false []),
  .common (.affine 22),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (2,3,9) true []),
  .common (.triangle (2,8,9) true []),
  .common (.affine 10),
  .common (.triangle (3,8,9) true []),
  .common (.triangle (0,5,8) true [])]

private def termsR5pm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R5pm.txt"

theorem rowR5pm_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR5pm, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR5pm.map TopFactor.expr) termsR5pm (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR7 : List TopFactor := [
  .top false false 8 [9],
  .top true false 8 [9],
  .top false false 9 [],
  .top true false 9 [],
  .top false true 8 [9],
  .top true true 8 [9],
  .common (.triangle (2,3,8) true [9]),
  .common (.triangle (3,4,8) false [9]),
  .common (.quad (0,2,4,1) true [5,6,7]),
  .common (.quad (0,3,8,4) true [9]),
  .common (.affine 4),
  .common (.affine 23),
  .common (.affine 20),
  .common (.affine 26),
  .common (.affine 24),
  .common (.affine 6),
  .common (.affine 29),
  .common (.affine 0),
  .common (.affine 36),
  .common (.affine 7),
  .common (.affine 1),
  .common (.affine 21),
  .common (.affine 22),
  .common (.affine 2),
  .common (.affine 5),
  .common (.affine 25),
  .common (.affine 31),
  .common (.affine 37),
  .common (.affine 27),
  .common (.affine 3),
  .common (.triangle (2,8,9) false []),
  .common (.triangle (3,4,9) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (2,3,9) true []),
  .common (.triangle (3,8,9) true []),
  .common (.triangle (1,3,9) true [])]

private def termsR7 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R7.txt"

theorem rowR7_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR7, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR7.map TopFactor.expr) termsR7 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

def factorsR9 : List TopFactor := [
  .top false false 9 [8],
  .top true false 9 [8],
  .top true false 8 [],
  .top false false 8 [],
  .top false true 9 [8],
  .top true true 9 [8],
  .common (.triangle (1,4,9) false [8]),
  .common (.triangle (3,4,9) false [8]),
  .common (.quad (0,2,3,1) true [5,6,7]),
  .common (.quad (0,3,9,4) true [8]),
  .common (.affine 25),
  .common (.affine 6),
  .common (.affine 20),
  .common (.affine 26),
  .common (.affine 22),
  .common (.affine 4),
  .common (.affine 29),
  .common (.affine 0),
  .common (.affine 24),
  .common (.affine 7),
  .common (.affine 1),
  .common (.affine 2),
  .common (.affine 37),
  .common (.affine 5),
  .common (.affine 21),
  .common (.affine 23),
  .common (.affine 27),
  .common (.affine 30),
  .common (.affine 36),
  .common (.affine 3),
  .common (.triangle (2,4,8) false []),
  .common (.triangle (3,4,8) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (1,8,9) false []),
  .common (.triangle (2,3,9) true []),
  .common (.triangle (4,8,9) true [])]

private def termsR9 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/ThreeLowerTwoTop/R9.txt"

theorem rowR9_false {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ f ∈ factorsR9, 0 ≤ f.expr.eval (unitCoordinates z)) : False := by
  apply TableCertificate.row_false (factorsR9.map TopFactor.expr) termsR9 (by decide +kernel)
    (unitCoordinates z) (unitCoordinates_mem hz)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
