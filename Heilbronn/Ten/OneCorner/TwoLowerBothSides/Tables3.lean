module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Factors
meta import Heilbronn.Common.DataReader

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cover SignTrace
open TwoLowerSideTop (Endpoints Box unitCoordinates unit_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsRULpmpmppmpmmm : List Factor := [
  .common (.affine 28),
  .common (.affine 30),
  .common (.affine 0),
  .common (.affine 3),
  .common (.triangle (0,1,3) false []),
  .common (.affine 6),
  .common (.side false false 7),
  .common (.affine 8),
  .common (.affine 9),
  .common (.affine 19),
  .common (.affine 32),
  .affineSum 0,
  .common (.affine 24),
  .common (.affine 35),
  .common (.affine 26),
  .common (.affine 31),
  .common (.affine 29),
  .common (.affine 1),
  .common (.affine 2),
  .common (.affine 5),
  .common (.affine 36),
  .drop false 8 [6],
  .common (.affine 4),
  .common (.affine 17),
  .common (.side true true 9),
  .drop true 8 [5],
  .common (.affine 20),
  .affineSum 1,
  .common (.affine 23),
  .common (.affine 27),
  .drop true 9 [5,6],
  .common (.side false true 7),
  .common (.affine 12),
  .common (.affine 18),
  .common (.affine 13),
  .common (.affine 14),
  .common (.affine 21),
  .common (.affine 10),
  .common (.affine 11),
  .common (.side true false 9),
  .common (.affine 25),
  .common (.affine 22),
  .common (.affine 33),
  .common (.affine 34),
  .common (.affine 7),
  .common (.triangle (0,2,4) true []),
  .common (.affine 16),
  .common (.triangle (0,2,4) true [5]),
  .drop false 7 [5,6],
  .common .lower,
  .affineSum 2,
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,3,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (0,1,7) false []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (3,4,7) true []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (1,5,8) true []),
  .common (.triangle (2,5,8) false []),
  .common (.triangle (0,1,9) false []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (3,4,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,5,8) true []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (1,7,8) true []),
  .common (.triangle (4,7,8) false []),
  .common (.triangle (2,4,8) false []),
  .common (.triangle (1,8,9) true []),
  .common (.triangle (2,7,8) true []),
  .common (.triangle (0,4,8) false []),
  .common (.triangle (0,4,5) false []),
  .common (.triangle (5,6,8) false []),
  .common (.triangle (5,8,9) true []),
  .common (.triangle (0,4,7) false [5,8]),
  .common (.triangle (0,7,8) true [5]),
  .common (.triangle (2,4,7) false [8]),
  .common (.quad (0,2,3,1) [5,6,8]),
  .common (.quad (0,5,8,1) [6]),
  .common (.quad (0,2,8,4) [5]),
  .common (.quad (0,2,8,6) [5]),
  .common (.quad (0,2,7,9) [5,6]),
  .common (.quad (0,7,8,6) [5]),
  .common (.quad (1,6,2,7) [5]),
  .common (.quad (2,7,3,4) [8]),
  .common (.quad (2,7,4,5) [8]),
  .common (.quad (2,8,9,6) [5]),
  .common .leftSupport]

private def termsRULpmpmppmpmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmppmpmmm.txt"

def boundListRULpmpmppmpmmm : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpmppmpmmm (i : ℕ) : ℚ × ℚ := (boundListRULpmpmppmpmmm)[i]?.getD (0,1)

theorem widthRULpmpmppmpmmm (i : ℕ) : (boundsRULpmpmppmpmmm i).1 < (boundsRULpmpmppmpmmm i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmppmpmmm[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmppmpmmm,he]

theorem rowRULpmpmppmpmmm_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmppmpmmm z)
    (hn : ∀ f ∈ factorsRULpmpmppmpmmm, 0 ≤ (f.expr .RUL boundsRULpmpmppmpmmm).eval (unitCoordinates boundsRULpmpmppmpmmm z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmppmpmmm.map (Factor.expr .RUL boundsRULpmpmppmpmmm)) termsRULpmpmppmpmmm
    (by decide +kernel) (unitCoordinates boundsRULpmpmppmpmmm z) (unit_mem hb widthRULpmpmppmpmmm)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmpmppmpmmpm : List Factor := [
  .common (.affine 0),
  .common (.affine 2),
  .common (.affine 30),
  .common (.affine 4),
  .common (.affine 5),
  .common (.affine 12),
  .common (.affine 6),
  .common (.affine 19),
  .common (.affine 7),
  .common (.side false false 7),
  .common (.affine 17),
  .common (.affine 14),
  .common (.affine 27),
  .common (.affine 29),
  .common (.side true true 9),
  .drop true 8 [5],
  .common (.affine 1),
  .common (.affine 21),
  .common (.affine 24),
  .common (.affine 35),
  .common (.affine 20),
  .common (.affine 3),
  .common (.affine 8),
  .common (.affine 15),
  .common (.affine 28),
  .drop false 8 [6],
  .common (.affine 9),
  .common (.triangle (0,1,3) false []),
  .common (.affine 10),
  .drop true 9 [5,6],
  .common (.affine 13),
  .drop false 7 [5,6],
  .common (.affine 18),
  .common (.affine 33),
  .common (.affine 25),
  .affineSum 1,
  .common (.affine 26),
  .common (.side false true 7),
  .common (.triangle (0,2,4) true []),
  .common (.affine 31),
  .common (.affine 23),
  .common (.affine 11),
  .common (.affine 16),
  .common (.affine 22),
  .affineSum 0,
  .common (.affine 34),
  .affineSum 2,
  .common (.affine 36),
  .common (.affine 32),
  .common (.side true false 9),
  .common (.triangle (1,2,4) true []),
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,3,5) false []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (3,4,7) true []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (0,7,8) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,5,8) true []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (1,7,8) true []),
  .common (.triangle (5,6,7) false []),
  .common (.triangle (1,8,9) true []),
  .common (.triangle (4,8,9) false []),
  .common (.triangle (5,6,8) false []),
  .common (.triangle (5,7,8) true []),
  .common (.triangle (3,5,6) false []),
  .common (.triangle (0,6,7) false [5]),
  .common (.triangle (1,2,6) false [5]),
  .common (.triangle (2,6,8) false [5]),
  .common (.triangle (2,6,9) false [5]),
  .common (.quad (0,2,7,6) [5]),
  .common (.quad (0,2,8,6) [5]),
  .common (.quad (1,6,2,4) [5,8]),
  .common (.quad (1,6,7,3) [8]),
  .common (.quad (2,8,9,6) [5]),
  .common .leftSupport]

private def termsRULpmpmppmpmmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmppmpmmpm.txt"

def boundListRULpmpmppmpmmpm : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpmppmpmmpm (i : ℕ) : ℚ × ℚ := (boundListRULpmpmppmpmmpm)[i]?.getD (0,1)

theorem widthRULpmpmppmpmmpm (i : ℕ) : (boundsRULpmpmppmpmmpm i).1 < (boundsRULpmpmppmpmmpm i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmppmpmmpm[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmppmpmmpm,he]

theorem rowRULpmpmppmpmmpm_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmppmpmmpm z)
    (hn : ∀ f ∈ factorsRULpmpmppmpmmpm, 0 ≤ (f.expr .RUL boundsRULpmpmppmpmmpm).eval (unitCoordinates boundsRULpmpmppmpmmpm z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmppmpmmpm.map (Factor.expr .RUL boundsRULpmpmppmpmmpm)) termsRULpmpmppmpmmpm
    (by decide +kernel) (unitCoordinates boundsRULpmpmppmpmmpm z) (unit_mem hb widthRULpmpmppmpmmpm)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmpmppmpmmpppm : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 28),
  .common (.affine 3),
  .common (.side false false 7),
  .common (.affine 5),
  .common (.affine 6),
  .common (.affine 27),
  .common (.affine 7),
  .common (.affine 12),
  .common (.affine 10),
  .common (.affine 17),
  .common (.affine 21),
  .common (.affine 8),
  .drop true 9 [5,6],
  .common (.affine 2),
  .common (.affine 4),
  .common (.triangle (0,1,3) false [6,8]),
  .common (.affine 29),
  .common (.affine 19),
  .affineSum 0,
  .drop true 8 [5],
  .common (.affine 18),
  .common (.affine 14),
  .common (.side true false 9),
  .common (.side true true 9),
  .common (.affine 16),
  .affineSum 1,
  .common (.affine 20),
  .common (.affine 23),
  .common (.affine 31),
  .common (.affine 24),
  .drop false 8 [6],
  .common (.affine 25),
  .common (.affine 30),
  .common (.affine 33),
  .common (.affine 36),
  .common (.affine 22),
  .common (.affine 11),
  .common (.affine 34),
  .common (.side false true 7),
  .common (.affine 15),
  .affineSum 2,
  .common (.triangle (0,1,3) false []),
  .common (.affine 32),
  .common (.affine 26),
  .common (.affine 9),
  .common (.affine 35),
  .common (.affine 13),
  .common (.triangle (0,2,4) true [5]),
  .common (.triangle (0,2,4) true []),
  .drop false 7 [5,6],
  .common (.triangle (1,2,4) true []),
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (2,6,7) false []),
  .common (.triangle (4,6,7) true []),
  .common (.triangle (0,1,8) false []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (0,1,9) false []),
  .common (.triangle (1,2,9) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,8) true []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (4,7,8) false []),
  .common (.triangle (1,3,8) false []),
  .common (.triangle (2,4,8) true []),
  .common (.triangle (5,6,7) true []),
  .common (.triangle (0,3,5) false []),
  .common (.triangle (0,4,5) false []),
  .common (.triangle (3,7,8) false []),
  .common (.triangle (3,5,6) false []),
  .common (.triangle (5,8,9) true []),
  .common (.triangle (3,6,8) false []),
  .common (.triangle (3,5,8) false []),
  .common (.triangle (0,7,8) true [5]),
  .common (.triangle (1,2,6) false [5]),
  .common (.triangle (2,6,8) false [5]),
  .common (.quad (0,3,4,1) [6,8]),
  .common (.quad (0,7,3,6) [5]),
  .common (.quad (0,7,8,9) [5,6]),
  .spread (1,6,2,3) 5 8 6 3 true,
  .common (.quad (1,6,2,9) [5]),
  .spread (1,6,7,3) 5 8 1 7 true,
  .common (.quad (3,8,6,7) [5]),
  .spread (3,9,6,7) 5 8 9 7 true,
  .common (.quad (4,9,5,7) [8])]

private def termsRULpmpmppmpmmpppm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmppmpmmpppm.txt"

def boundListRULpmpmppmpmmpppm : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpmppmpmmpppm (i : ℕ) : ℚ × ℚ := (boundListRULpmpmppmpmmpppm)[i]?.getD (0,1)

theorem widthRULpmpmppmpmmpppm (i : ℕ) : (boundsRULpmpmppmpmmpppm i).1 < (boundsRULpmpmppmpmmpppm i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmppmpmmpppm[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmppmpmmpppm,he]

theorem rowRULpmpmppmpmmpppm_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmppmpmmpppm z)
    (hn : ∀ f ∈ factorsRULpmpmppmpmmpppm, 0 ≤ (f.expr .RUL boundsRULpmpmppmpmmpppm).eval (unitCoordinates boundsRULpmpmppmpmmpppm z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmppmpmmpppm.map (Factor.expr .RUL boundsRULpmpmppmpmmpppm)) termsRULpmpmppmpmmpppm
    (by decide +kernel) (unitCoordinates boundsRULpmpmppmpmmpppm z) (unit_mem hb widthRULpmpmppmpmmpppm)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmpmppmpmmpppp : List Factor := [
  .common (.affine 0),
  .common (.affine 7),
  .common (.side true false 9),
  .common (.affine 17),
  .common (.affine 31),
  .common (.affine 18),
  .common (.affine 25),
  .common (.affine 1),
  .common (.affine 8),
  .common (.affine 2),
  .common (.affine 14),
  .common (.affine 3),
  .common (.affine 4),
  .drop false 8 [6],
  .common (.affine 20),
  .common (.affine 6),
  .common (.affine 23),
  .common (.affine 29),
  .common (.affine 10),
  .common (.affine 21),
  .affineSum 0,
  .common (.affine 9),
  .drop false 7 [5,6],
  .common (.affine 11),
  .common (.affine 12),
  .drop true 9 [5,6],
  .common (.affine 15),
  .common (.affine 16),
  .common (.affine 27),
  .common (.affine 19),
  .common (.affine 30),
  .common (.side false true 7),
  .common (.affine 24),
  .drop true 8 [5],
  .common (.affine 26),
  .common (.triangle (0,2,4) true []),
  .common (.affine 35),
  .common (.affine 32),
  .common (.affine 22),
  .affineSum 1,
  .common (.affine 36),
  .common (.triangle (0,1,3) false []),
  .common (.affine 5),
  .common (.affine 28),
  .common (.side true true 9),
  .common (.side false false 7),
  .common (.affine 13),
  .common (.affine 34),
  .common (.affine 33),
  .affineSum 2,
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,3,6) false []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (3,4,7) true []),
  .common (.triangle (0,1,8) false []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (0,5,9) true []),
  .common (.triangle (0,5,8) true []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (1,7,8) true []),
  .common (.triangle (1,3,8) false []),
  .common (.triangle (5,6,7) true []),
  .common (.triangle (7,8,9) true []),
  .common (.triangle (0,3,5) true []),
  .common (.triangle (1,8,9) true []),
  .common (.triangle (3,7,8) false []),
  .common (.triangle (5,6,8) false []),
  .common (.triangle (3,6,8) false []),
  .common (.triangle (3,5,6) false []),
  .common (.triangle (0,1,8) false [6]),
  .common (.triangle (0,3,6) true [5]),
  .common (.triangle (0,7,9) true [5,6]),
  .common (.triangle (1,2,6) false [5]),
  .common (.triangle (2,6,9) false [5]),
  .common (.quad (0,3,9,1) [5,6,8]),
  .common (.quad (0,5,9,1) [6]),
  .common (.quad (0,7,9,1) [5,6]),
  .common (.quad (0,2,8,6) [5]),
  .common (.quad (0,3,4,9) [5,6,8]),
  .common (.quad (0,7,3,6) [5]),
  .common (.quad (0,3,8,6) [5]),
  .common (.quad (0,7,4,9) [5,6,8]),
  .common (.quad (0,5,8,9) [6]),
  .spread (1,6,2,3) 5 8 6 3 true,
  .common (.quad (2,8,9,6) [5]),
  .common (.quad (3,8,6,7) [5]),
  .mesh (1,3,0,5,8,6) true 1]

private def termsRULpmpmppmpmmpppp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmppmpmmpppp.txt"

def boundListRULpmpmppmpmmpppp : List (ℚ × ℚ) := [(823/1000,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpmppmpmmpppp (i : ℕ) : ℚ × ℚ := (boundListRULpmpmppmpmmpppp)[i]?.getD (0,1)

theorem widthRULpmpmppmpmmpppp (i : ℕ) : (boundsRULpmpmppmpmmpppp i).1 < (boundsRULpmpmppmpmmpppp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmppmpmmpppp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmppmpmmpppp,he]

theorem rowRULpmpmppmpmmpppp_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmppmpmmpppp z)
    (hn : ∀ f ∈ factorsRULpmpmppmpmmpppp, 0 ≤ (f.expr .RUL boundsRULpmpmppmpmmpppp).eval (unitCoordinates boundsRULpmpmppmpmmpppp z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmppmpmmpppp.map (Factor.expr .RUL boundsRULpmpmppmpmmpppp)) termsRULpmpmppmpmmpppp
    (by decide +kernel) (unitCoordinates boundsRULpmpmppmpmmpppp z) (unit_mem hb widthRULpmpmppmpmmpppp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmpmppmpmp : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 29),
  .common (.affine 31),
  .drop false 8 [6],
  .common (.affine 2),
  .common (.affine 3),
  .drop true 8 [5],
  .common (.affine 7),
  .common (.triangle (0,1,3) false []),
  .common (.side false false 7),
  .common (.affine 12),
  .common (.affine 17),
  .common (.affine 21),
  .common (.affine 18),
  .common (.affine 30),
  .common (.affine 19),
  .common (.triangle (0,2,4) true []),
  .common (.affine 22),
  .common (.affine 25),
  .common (.affine 34),
  .common (.side true false 9),
  .common (.affine 11),
  .common (.side true true 9),
  .common (.affine 5),
  .common (.affine 27),
  .common (.affine 8),
  .common (.affine 32),
  .common (.affine 13),
  .common (.affine 14),
  .common (.affine 35),
  .common (.affine 4),
  .common (.affine 10),
  .common (.affine 16),
  .common (.affine 23),
  .drop true 9 [5,6],
  .common (.triangle (0,1,3) false [6]),
  .common (.affine 28),
  .common (.affine 26),
  .common (.affine 33),
  .common (.affine 24),
  .common (.affine 6),
  .common (.affine 9),
  .affineSum 1,
  .common (.affine 15),
  .affineSum 2,
  .affineSum 0,
  .drop false 7 [5,6],
  .common (.side false true 7),
  .common (.affine 20),
  .common .lower,
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (0,1,5) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (2,3,5) true []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (0,2,8) true []),
  .common (.triangle (1,2,9) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (3,4,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (3,7,9) false []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (4,7,8) false []),
  .common (.triangle (2,8,9) true []),
  .common (.triangle (3,8,9) false []),
  .common (.triangle (1,3,8) true []),
  .common (.triangle (1,8,9) true []),
  .common (.triangle (3,6,8) false []),
  .common (.triangle (0,2,8) true [5]),
  .common (.triangle (0,5,9) true [6]),
  .common (.triangle (0,8,9) true [6]),
  .common (.triangle (1,2,6) false [5]),
  .common (.triangle (1,3,9) true [8]),
  .common (.triangle (2,3,9) true [8]),
  .common (.triangle (2,6,8) false [5]),
  .common (.quad (0,2,3,1) [5,6]),
  .common (.quad (0,3,9,1) [6,8]),
  .common (.quad (0,2,8,6) [5]),
  .common (.quad (0,2,7,8) [5]),
  .common (.quad (0,5,8,9) [6]),
  .common (.quad (1,3,4,9) [8]),
  .common (.quad (2,7,8,6) [5]),
  .rightSupport]

private def termsRULpmpmppmpmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmppmpmp.txt"

def boundListRULpmpmppmpmp : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpmppmpmp (i : ℕ) : ℚ × ℚ := (boundListRULpmpmppmpmp)[i]?.getD (0,1)

theorem widthRULpmpmppmpmp (i : ℕ) : (boundsRULpmpmppmpmp i).1 < (boundsRULpmpmppmpmp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmppmpmp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmppmpmp,he]

theorem rowRULpmpmppmpmp_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmppmpmp z)
    (hn : ∀ f ∈ factorsRULpmpmppmpmp, 0 ≤ (f.expr .RUL boundsRULpmpmppmpmp).eval (unitCoordinates boundsRULpmpmppmpmp z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmppmpmp.map (Factor.expr .RUL boundsRULpmpmppmpmp)) termsRULpmpmppmpmp
    (by decide +kernel) (unitCoordinates boundsRULpmpmppmpmp z) (unit_mem hb widthRULpmpmppmpmp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
