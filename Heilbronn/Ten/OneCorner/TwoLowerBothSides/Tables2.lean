module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Factors
meta import Heilbronn.Common.DataReader

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cover SignTrace
open TwoLowerSideTop (Endpoints Box unitCoordinates unit_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsRULmp : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 7),
  .common (.affine 12),
  .common (.affine 29),
  .common (.affine 3),
  .common (.affine 22),
  .common (.affine 25),
  .common (.affine 27),
  .common (.affine 16),
  .common (.affine 17),
  .common (.affine 18),
  .common (.affine 20),
  .common (.affine 24),
  .common (.affine 28),
  .common (.triangle (0,2,4) true []),
  .affineSum 0,
  .common (.triangle (0,1,3) false []),
  .common (.affine 8),
  .drop true 7 [5],
  .common (.affine 6),
  .common (.affine 10),
  .common (.affine 31),
  .common (.affine 14),
  .common (.affine 15),
  .common (.side false false 7),
  .affineSum 2,
  .common (.affine 19),
  .common (.affine 30),
  .common (.affine 26),
  .common (.affine 2),
  .common (.affine 4),
  .common (.affine 23),
  .common (.side true false 9),
  .common (.affine 5),
  .common (.side false true 7),
  .common (.side true true 9),
  .affineSum 1,
  .common (.affine 13),
  .common (.affine 32),
  .common (.affine 9),
  .common (.affine 34),
  .common (.affine 33),
  .drop true 9 [5],
  .common (.triangle (0,2,4) true [5]),
  .common (.affine 36),
  .common (.affine 11),
  .drop false 7 [6],
  .common (.affine 35),
  .drop true 8 [5],
  .common (.affine 21),
  .common .lower,
  .common (.triangle (1,5,6) false []),
  .common (.triangle (0,1,5) false []),
  .common (.triangle (0,2,5) true []),
  .common (.triangle (1,4,5) false []),
  .common (.triangle (2,3,5) true []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (1,2,6) false []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (3,4,7) true []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (1,6,7) true []),
  .common (.triangle (2,6,7) false []),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (0,1,9) false []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (3,4,9) true []),
  .common (.triangle (1,3,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (2,5,6) false []),
  .common (.triangle (0,5,7) true []),
  .common (.triangle (0,3,5) false []),
  .common (.triangle (2,7,8) true []),
  .common (.triangle (2,7,9) true []),
  .common (.triangle (5,6,9) false []),
  .common (.quad (0,5,3,1) [6]),
  .common (.quad (0,7,3,1) [6]),
  .common (.quad (0,5,4,1) [6])]

private def termsRULmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULmp.txt"

def boundListRULmp : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (317/1000,669/1000), (447/500,1), (317/1000,11/25), (21/200,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULmp (i : ℕ) : ℚ × ℚ := (boundListRULmp)[i]?.getD (0,1)

theorem widthRULmp (i : ℕ) : (boundsRULmp i).1 < (boundsRULmp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULmp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULmp,he]

theorem rowRULmp_false {z : ℕ → ℝ} (hb : Box boundsRULmp z)
    (hn : ∀ f ∈ factorsRULmp, 0 ≤ (f.expr .RUL boundsRULmp).eval (unitCoordinates boundsRULmp z)) : False := by
  apply TableCertificate.row_false (factorsRULmp.map (Factor.expr .RUL boundsRULmp)) termsRULmp
    (by decide +kernel) (unitCoordinates boundsRULmp z) (unit_mem hb widthRULmp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmmm : List Factor := [
  .common (.affine 0),
  .affineSum 1,
  .common (.affine 5),
  .common (.affine 21),
  .common (.affine 10),
  .common (.affine 25),
  .common (.affine 14),
  .common (.affine 16),
  .common (.affine 20),
  .common (.side true true 9),
  .common (.affine 22),
  .common (.affine 24),
  .common (.side false false 7),
  .affineSum 0,
  .common (.triangle (0,1,3) false []),
  .drop true 9 [5],
  .common (.affine 26),
  .common (.affine 28),
  .common (.affine 30),
  .common (.side true false 9),
  .common (.affine 35),
  .common (.affine 1),
  .common (.affine 2),
  .common (.affine 12),
  .common (.affine 3),
  .common (.triangle (0,2,4) true []),
  .common (.affine 7),
  .drop false 9 [6],
  .common (.affine 8),
  .drop false 7 [5,6],
  .common (.affine 13),
  .common (.affine 27),
  .common (.affine 23),
  .drop false 8 [5,6],
  .common (.affine 36),
  .common (.affine 29),
  .common (.affine 9),
  .common (.affine 17),
  .common (.affine 6),
  .common (.affine 32),
  .common (.affine 31),
  .common (.affine 11),
  .common (.affine 18),
  .common (.affine 33),
  .affineSum 2,
  .common (.affine 4),
  .common (.affine 19),
  .common (.affine 34),
  .common (.affine 15),
  .common (.side false true 7),
  .common (.triangle (0,1,3) false [6]),
  .center,
  .common (.triangle (0,1,2) false []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (0,1,5) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (0,2,6) true []),
  .common (.triangle (3,4,6) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (4,6,7) true []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (2,6,8) false []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (2,3,9) true []),
  .common (.triangle (2,6,9) false []),
  .common (.triangle (3,6,9) false []),
  .common (.triangle (4,7,9) false []),
  .common (.triangle (0,5,9) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,8) false []),
  .common (.triangle (0,6,9) false []),
  .common (.triangle (0,3,6) true []),
  .common (.triangle (0,4,6) true []),
  .common (.triangle (2,7,8) true []),
  .common (.triangle (3,7,8) false []),
  .common (.triangle (0,1,8) false [5,6]),
  .common (.triangle (0,8,9) true [5]),
  .common (.triangle (1,2,6) false [5]),
  .common (.quad (0,4,9,1) [6]),
  .common (.quad (1,6,2,7) [5]),
  .common (.quad (1,6,2,8) [5]),
  .common (.quad (2,4,9,6) [5])]

private def termsRULpmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmmm.txt"

def boundListRULpmmm : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (197/250,907/1000), (21/200,907/1000), (317/1000,11/25), (447/500,1)]

def boundsRULpmmm (i : ℕ) : ℚ × ℚ := (boundListRULpmmm)[i]?.getD (0,1)

theorem widthRULpmmm (i : ℕ) : (boundsRULpmmm i).1 < (boundsRULpmmm i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmmm[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmmm,he]

theorem rowRULpmmm_false {z : ℕ → ℝ} (hb : Box boundsRULpmmm z)
    (hn : ∀ f ∈ factorsRULpmmm, 0 ≤ (f.expr .RUL boundsRULpmmm).eval (unitCoordinates boundsRULpmmm z)) : False := by
  apply TableCertificate.row_false (factorsRULpmmm.map (Factor.expr .RUL boundsRULpmmm)) termsRULpmmm
    (by decide +kernel) (unitCoordinates boundsRULpmmm z) (unit_mem hb widthRULpmmm)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmmp : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 12),
  .common (.affine 2),
  .common (.affine 17),
  .common (.affine 5),
  .common (.affine 6),
  .common (.affine 28),
  .common (.affine 9),
  .common (.affine 27),
  .common (.affine 23),
  .common (.triangle (0,1,3) false []),
  .common (.affine 29),
  .common (.side true true 9),
  .common (.affine 30),
  .common (.affine 24),
  .common (.side false false 7),
  .common (.affine 8),
  .common (.affine 3),
  .common (.affine 18),
  .affineSum 2,
  .common (.affine 13),
  .common (.affine 20),
  .common (.affine 10),
  .common (.affine 11),
  .common (.affine 19),
  .common (.affine 32),
  .common (.affine 34),
  .affineSum 1,
  .common (.affine 14),
  .drop true 9 [5,6],
  .common (.affine 21),
  .affineSum 0,
  .common (.affine 4),
  .common (.affine 7),
  .common (.affine 15),
  .common (.affine 31),
  .common (.affine 36),
  .common (.affine 16),
  .common (.affine 22),
  .common (.triangle (0,2,4) true []),
  .common (.side true false 9),
  .drop false 7 [5,6],
  .common (.affine 35),
  .drop false 8 [5,6],
  .common (.affine 25),
  .common (.side false true 7),
  .common (.affine 33),
  .common (.affine 26),
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (0,2,6) true []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (3,4,7) true []),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (3,5,9) false []),
  .common (.triangle (0,7,9) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,5,8) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (2,7,8) true []),
  .common (.triangle (4,8,9) false []),
  .common (.triangle (5,8,9) true []),
  .common (.triangle (0,1,8) false [5,6]),
  .common (.triangle (0,8,9) true [5,6]),
  .common (.triangle (1,2,6) false [5]),
  .common (.quad (0,2,4,1) [5,6]),
  .common (.quad (0,5,9,1) [6])]

private def termsRULpmmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmmp.txt"

def boundListRULpmmp : List (ℚ × ℚ) := [(3943/5000,22/25), (3943/5000,22/25), (5579/10000,22/25), (5579/10000,22/25), (317/1000,6687/10000), (66/625,4573/10000), (66/625,4573/10000), (66/625,6687/10000), (8943/10000,1), (66/625,11/25), (3943/5000,907/1000), (66/625,907/1000), (66/625,11/25), (8943/10000,1)]

def boundsRULpmmp (i : ℕ) : ℚ × ℚ := (boundListRULpmmp)[i]?.getD (0,1)

theorem widthRULpmmp (i : ℕ) : (boundsRULpmmp i).1 < (boundsRULpmmp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmmp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmmp,he]

theorem rowRULpmmp_false {z : ℕ → ℝ} (hb : Box boundsRULpmmp z)
    (hn : ∀ f ∈ factorsRULpmmp, 0 ≤ (f.expr .RUL boundsRULpmmp).eval (unitCoordinates boundsRULpmmp z)) : False := by
  apply TableCertificate.row_false (factorsRULpmmp.map (Factor.expr .RUL boundsRULpmmp)) termsRULpmmp
    (by decide +kernel) (unitCoordinates boundsRULpmmp z) (unit_mem hb widthRULpmmp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmpmm : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 2),
  .common (.affine 3),
  .common (.affine 10),
  .common (.side true true 9),
  .common (.affine 25),
  .common (.triangle (0,2,4) true []),
  .drop false 8 [6],
  .drop true 8 [5],
  .common (.affine 27),
  .common (.side true false 9),
  .common (.affine 30),
  .common (.side false false 7),
  .common (.affine 26),
  .drop false 7 [5,6],
  .common (.affine 7),
  .common (.affine 29),
  .common (.affine 11),
  .common (.affine 22),
  .drop false 9 [6],
  .common (.affine 23),
  .common (.affine 31),
  .common (.affine 24),
  .common (.affine 36),
  .common (.affine 34),
  .affineSum 0,
  .common (.affine 32),
  .common (.affine 6),
  .common (.affine 28),
  .common (.affine 17),
  .common (.affine 21),
  .common (.affine 16),
  .common (.affine 33),
  .common (.affine 9),
  .common (.affine 14),
  .affineSum 1,
  .common (.triangle (0,1,3) false []),
  .common (.affine 18),
  .common (.affine 20),
  .affineSum 2,
  .common (.affine 4),
  .common (.affine 5),
  .common (.affine 12),
  .common (.side false true 7),
  .common (.affine 8),
  .common (.affine 13),
  .common .fan,
  .center,
  .common (.triangle (1,5,6) false []),
  .common (.triangle (0,2,5) true []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (1,4,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.affine 19),
  .common (.triangle (0,2,6) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (3,4,7) true []),
  .common (.triangle (0,4,7) false []),
  .common (.triangle (0,2,8) true []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (1,2,9) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (2,6,9) false []),
  .common (.triangle (0,7,8) true []),
  .common (.triangle (0,6,7) false []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,8) true []),
  .common (.triangle (0,6,9) false []),
  .common (.triangle (5,6,8) false []),
  .common (.triangle (5,6,9) false []),
  .common (.triangle (0,2,8) true [5]),
  .common (.triangle (1,2,6) false [5]),
  .drop true 9 [5],
  .common (.triangle (2,6,8) false [5]),
  .common (.quad (0,2,9,6) [5]),
  .common (.quad (1,6,2,8) [5])]

private def termsRULpmpmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmm.txt"

def boundListRULpmpmm : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (317/1000,11/25), (447/500,1)]

def boundsRULpmpmm (i : ℕ) : ℚ × ℚ := (boundListRULpmpmm)[i]?.getD (0,1)

theorem widthRULpmpmm (i : ℕ) : (boundsRULpmpmm i).1 < (boundsRULpmpmm i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmm[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmm,he]

theorem rowRULpmpmm_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmm z)
    (hn : ∀ f ∈ factorsRULpmpmm, 0 ≤ (f.expr .RUL boundsRULpmpmm).eval (unitCoordinates boundsRULpmpmm z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmm.map (Factor.expr .RUL boundsRULpmpmm)) termsRULpmpmm
    (by decide +kernel) (unitCoordinates boundsRULpmpmm z) (unit_mem hb widthRULpmpmm)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmpmpm : List Factor := [
  .common (.affine 23),
  .common (.affine 29),
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 24),
  .common (.affine 7),
  .common (.affine 8),
  .common (.affine 17),
  .common (.affine 10),
  .common (.affine 27),
  .common (.affine 30),
  .common (.affine 33),
  .drop true 8 [5],
  .common (.side true false 9),
  .common (.affine 5),
  .common (.affine 6),
  .common (.affine 31),
  .common (.side true true 9),
  .common (.affine 12),
  .common (.affine 19),
  .common (.affine 9),
  .common (.affine 14),
  .common (.affine 26),
  .common (.triangle (0,2,4) true []),
  .drop false 8 [6],
  .common (.affine 18),
  .common (.affine 21),
  .common (.affine 34),
  .common (.affine 13),
  .affineSum 1,
  .common (.affine 16),
  .affineSum 0,
  .common (.affine 22),
  .common (.side false false 7),
  .common (.affine 20),
  .common (.affine 32),
  .common (.affine 36),
  .common (.affine 28),
  .drop false 7 [5,6,8],
  .common (.affine 35),
  .common (.affine 2),
  .common (.side false true 7),
  .common (.affine 3),
  .common (.affine 11),
  .common (.affine 25),
  .common (.triangle (0,1,3) false []),
  .common (.affine 15),
  .common (.affine 4),
  .affineSum 2,
  .drop true 9 [5,6],
  .common .lower,
  .upperQuad 8,
  .upperQuad 9,
  .common (.triangle (0,2,5) true []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (0,2,6) true []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (0,4,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (0,2,8) true []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (2,5,8) false []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (3,4,9) true []),
  .common (.triangle (1,3,9) true []),
  .common (.triangle (1,5,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (2,6,9) false []),
  .common (.triangle (0,7,8) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (1,7,8) false []),
  .common (.triangle (7,8,9) false []),
  .common (.triangle (5,6,7) false []),
  .common (.triangle (5,8,9) true []),
  .common (.triangle (3,5,6) false []),
  .common (.triangle (0,5,9) true [6]),
  .common (.triangle (0,6,7) false [5]),
  .common (.triangle (0,7,8) true [5]),
  .common (.triangle (1,2,6) false [5]),
  .common (.triangle (2,6,8) false [5]),
  .common (.quad (0,5,9,1) [6]),
  .common (.quad (0,7,8,6) [5]),
  .spread (1,6,2,7) 5 8 1 2 false,
  .spread (1,6,2,7) 5 8 1 2 true,
  .spread (1,6,2,7) 5 8 6 7 true,
  .common (.quad (1,6,2,9) [5]),
  .common (.quad (2,7,3,6) [5]),
  .mesh (7,0,9,6,5,8) true 0]

private def termsRULpmpmpm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmpm.txt"

def boundListRULpmpmpm : List (ℚ × ℚ) := [(823/1000,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (187/200,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpmpm (i : ℕ) : ℚ × ℚ := (boundListRULpmpmpm)[i]?.getD (0,1)

theorem widthRULpmpmpm (i : ℕ) : (boundsRULpmpmpm i).1 < (boundsRULpmpmpm i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmpm[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmpm,he]

theorem rowRULpmpmpm_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmpm z)
    (hn : ∀ f ∈ factorsRULpmpmpm, 0 ≤ (f.expr .RUL boundsRULpmpmpm).eval (unitCoordinates boundsRULpmpmpm z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmpm.map (Factor.expr .RUL boundsRULpmpmpm)) termsRULpmpmpm
    (by decide +kernel) (unitCoordinates boundsRULpmpmpm z) (unit_mem hb widthRULpmpmpm)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
