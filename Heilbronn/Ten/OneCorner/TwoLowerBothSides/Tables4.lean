module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Factors
meta import Heilbronn.Common.DataReader

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cover SignTrace
open TwoLowerSideTop (Endpoints Box unitCoordinates unit_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsRULpmpmppmpp : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 29),
  .common (.affine 2),
  .common (.side false false 7),
  .common (.affine 3),
  .common (.affine 18),
  .common (.affine 12),
  .common (.side true true 9),
  .common (.affine 15),
  .common (.affine 17),
  .affineSum 1,
  .common (.affine 20),
  .common (.affine 27),
  .common (.affine 24),
  .common (.affine 14),
  .affineSum 2,
  .drop false 8 [6],
  .common (.affine 10),
  .common (.affine 23),
  .common (.affine 4),
  .common (.affine 7),
  .common (.affine 30),
  .common (.affine 36),
  .drop true 8 [5],
  .common (.affine 31),
  .common (.affine 21),
  .common (.affine 32),
  .common (.affine 19),
  .common (.affine 22),
  .drop false 7 [5,6],
  .common (.affine 9),
  .affineSum 0,
  .common (.affine 25),
  .common (.affine 6),
  .common (.affine 8),
  .common (.triangle (0,1,3) false [6]),
  .common (.affine 5),
  .common (.affine 16),
  .common (.triangle (0,2,4) true []),
  .common (.affine 28),
  .common (.affine 35),
  .common (.affine 26),
  .common (.affine 11),
  .drop true 9 [5,6],
  .common (.affine 13),
  .common (.side true false 9),
  .common (.side false true 7),
  .common (.triangle (0,1,3) false []),
  .common (.affine 33),
  .common (.affine 34),
  .common .lower,
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (3,4,7) true []),
  .common (.triangle (0,3,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (0,1,9) false []),
  .common (.triangle (1,2,9) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (1,5,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (3,8,9) true []),
  .common (.triangle (1,8,9) true []),
  .common (.triangle (2,7,9) true []),
  .common (.triangle (3,6,8) false []),
  .common (.triangle (4,8,9) false []),
  .common (.triangle (3,4,9) true [8]),
  .common (.quad (0,5,9,1) [6]),
  .common (.quad (0,2,8,6) [5]),
  .common (.quad (1,6,2,3) [5]),
  .common (.quad (1,3,4,9) [8]),
  .rightSupport]

private def termsRULpmpmppmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmppmpp.txt"

def boundListRULpmpmppmpp : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpmppmpp (i : ℕ) : ℚ × ℚ := (boundListRULpmpmppmpp)[i]?.getD (0,1)

theorem widthRULpmpmppmpp (i : ℕ) : (boundsRULpmpmppmpp i).1 < (boundsRULpmpmppmpp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmppmpp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmppmpp,he]

theorem rowRULpmpmppmpp_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmppmpp z)
    (hn : ∀ f ∈ factorsRULpmpmppmpp, 0 ≤ (f.expr .RUL boundsRULpmpmppmpp).eval (unitCoordinates boundsRULpmpmppmpp z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmppmpp.map (Factor.expr .RUL boundsRULpmpmppmpp)) termsRULpmpmppmpp
    (by decide +kernel) (unitCoordinates boundsRULpmpmppmpp z) (unit_mem hb widthRULpmpmppmpp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmpmppp : List Factor := [
  .common (.affine 0),
  .common (.affine 13),
  .common (.affine 3),
  .common (.affine 8),
  .common (.affine 11),
  .common (.affine 34),
  .common (.triangle (0,2,4) true []),
  .drop true 8 [5],
  .common (.affine 5),
  .common (.affine 17),
  .common (.affine 6),
  .common (.affine 28),
  .affineSum 2,
  .common (.side false false 7),
  .common (.affine 30),
  .common (.affine 12),
  .common (.affine 27),
  .common (.affine 31),
  .common (.affine 21),
  .common (.affine 24),
  .common (.affine 32),
  .common (.affine 1),
  .common (.affine 2),
  .common (.affine 14),
  .common (.affine 18),
  .drop false 8 [6],
  .common (.affine 25),
  .common (.side true true 9),
  .common (.side true false 9),
  .common (.affine 23),
  .common (.affine 10),
  .common (.affine 15),
  .common (.affine 19),
  .affineSum 1,
  .common (.affine 16),
  .common (.affine 22),
  .common (.triangle (0,1,3) false []),
  .common (.affine 35),
  .common (.affine 4),
  .common (.affine 7),
  .common (.affine 20),
  .affineSum 0,
  .common (.triangle (0,2,4) true [5]),
  .common (.affine 33),
  .common (.affine 9),
  .common (.affine 26),
  .drop true 9 [5,6],
  .common (.affine 29),
  .common (.side false true 7),
  .drop false 7 [5,6],
  .common (.affine 36),
  .common .lower,
  .common .fan,
  .common (.triangle (1,2,4) true []),
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (0,1,7) false []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (3,5,7) true []),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (2,5,8) false []),
  .common (.triangle (0,1,9) false []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (3,4,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (4,5,9) false []),
  .common (.triangle (0,6,7) false []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,5,8) true []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (4,7,8) true []),
  .common (.triangle (2,7,8) true []),
  .common (.triangle (3,7,8) false []),
  .common (.triangle (2,4,8) false []),
  .common (.triangle (4,8,9) false []),
  .common (.triangle (0,4,5) false []),
  .common (.triangle (2,3,4) true [8]),
  .common (.triangle (3,4,7) true [8]),
  .common (.quad (0,7,4,1) [5,6]),
  .common (.quad (0,5,4,9) [6]),
  .common (.quad (1,7,3,4) [8]),
  .common (.quad (2,7,3,4) [8]),
  .common (.quad (2,3,4,9) [8]),
  .common (.quad (2,7,8,6) [5])]

private def termsRULpmpmppp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpmppp.txt"

def boundListRULpmpmppp : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpmppp (i : ℕ) : ℚ × ℚ := (boundListRULpmpmppp)[i]?.getD (0,1)

theorem widthRULpmpmppp (i : ℕ) : (boundsRULpmpmppp i).1 < (boundsRULpmpmppp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpmppp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpmppp,he]

theorem rowRULpmpmppp_false {z : ℕ → ℝ} (hb : Box boundsRULpmpmppp z)
    (hn : ∀ f ∈ factorsRULpmpmppp, 0 ≤ (f.expr .RUL boundsRULpmpmppp).eval (unitCoordinates boundsRULpmpmppp z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpmppp.map (Factor.expr .RUL boundsRULpmpmppp)) termsRULpmpmppp
    (by decide +kernel) (unitCoordinates boundsRULpmpmppp z) (unit_mem hb widthRULpmpmppp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpmpp : List Factor := [
  .common (.affine 0),
  .common (.affine 27),
  .common (.affine 1),
  .common (.affine 21),
  .common (.affine 24),
  .common (.affine 3),
  .common (.affine 10),
  .common (.affine 7),
  .common (.affine 17),
  .common (.affine 23),
  .common (.affine 8),
  .common (.affine 30),
  .common (.side false false 7),
  .common (.affine 14),
  .common (.affine 25),
  .common (.affine 31),
  .affineSum 1,
  .common (.affine 22),
  .common (.affine 29),
  .common (.affine 32),
  .affineSum 0,
  .common (.affine 5),
  .common (.affine 6),
  .common (.affine 12),
  .common (.affine 9),
  .common (.side true true 9),
  .common (.affine 13),
  .common (.affine 15),
  .common (.affine 16),
  .common (.affine 28),
  .common (.affine 26),
  .common (.affine 33),
  .common (.triangle (0,2,4) true []),
  .common (.affine 2),
  .common (.affine 18),
  .common (.affine 20),
  .common (.affine 34),
  .drop false 7 [5,6],
  .common (.affine 11),
  .common (.triangle (0,1,3) false []),
  .common (.affine 36),
  .affineSum 2,
  .common (.affine 4),
  .common (.side true false 9),
  .drop true 8 [5,6],
  .drop true 9 [5,6],
  .common (.side false true 7),
  .common (.affine 19),
  .common .lower,
  .common (.triangle (1,2,3) true []),
  .common (.triangle (1,3,4) true []),
  .common (.triangle (0,5,6) true []),
  .common (.affine 35),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (2,3,6) true []),
  .common (.triangle (2,4,6) true []),
  .common (.triangle (3,4,6) true []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (2,6,7) false []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (1,6,8) true []),
  .common (.triangle (0,1,9) false []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,6,8) true []),
  .common (.triangle (1,8,9) true []),
  .common (.triangle (4,8,9) false []),
  .common (.triangle (5,6,8) false []),
  .common (.triangle (5,8,9) true []),
  .common (.triangle (6,8,9) true []),
  .common (.triangle (0,2,8) true [5,6]),
  .common (.triangle (0,2,9) true [5,6]),
  .common (.triangle (0,5,8) true [6]),
  .common (.triangle (1,2,6) false [5]),
  .common (.triangle (2,6,9) false [5]),
  .common (.quad (1,6,2,9) [5])]

private def termsRULpmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpmpp.txt"

def boundListRULpmpp : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (21/200,907/1000), (197/250,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpmpp (i : ℕ) : ℚ × ℚ := (boundListRULpmpp)[i]?.getD (0,1)

theorem widthRULpmpp (i : ℕ) : (boundsRULpmpp i).1 < (boundsRULpmpp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpmpp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpmpp,he]

theorem rowRULpmpp_false {z : ℕ → ℝ} (hb : Box boundsRULpmpp z)
    (hn : ∀ f ∈ factorsRULpmpp, 0 ≤ (f.expr .RUL boundsRULpmpp).eval (unitCoordinates boundsRULpmpp z)) : False := by
  apply TableCertificate.row_false (factorsRULpmpp.map (Factor.expr .RUL boundsRULpmpp)) termsRULpmpp
    (by decide +kernel) (unitCoordinates boundsRULpmpp z) (unit_mem hb widthRULpmpp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULpp : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 27),
  .common (.affine 3),
  .common (.affine 26),
  .common (.affine 4),
  .common (.affine 5),
  .common (.affine 17),
  .common (.affine 30),
  .common (.triangle (0,2,4) true []),
  .drop true 8 [5],
  .common (.affine 22),
  .common (.affine 28),
  .drop true 7 [5],
  .common (.side false false 7),
  .common (.affine 31),
  .common (.affine 6),
  .common (.side true true 9),
  .common (.side false true 7),
  .common (.affine 7),
  .common (.affine 19),
  .common (.affine 9),
  .common (.affine 12),
  .common (.triangle (0,1,3) false []),
  .common (.affine 14),
  .common (.affine 16),
  .common (.affine 33),
  .common (.affine 25),
  .common (.affine 36),
  .drop true 9 [5],
  .common (.affine 24),
  .drop false 7 [6],
  .common (.affine 34),
  .affineSum 1,
  .common (.affine 2),
  .common (.affine 8),
  .common (.affine 18),
  .common (.affine 29),
  .common (.affine 32),
  .common (.affine 10),
  .common (.affine 21),
  .common (.triangle (0,2,4) true [5]),
  .common (.affine 11),
  .common (.affine 35),
  .affineSum 2,
  .common (.affine 13),
  .common (.affine 23),
  .common .fan,
  .center,
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (1,2,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (1,4,7) false []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (1,6,7) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (2,3,9) true []),
  .common (.triangle (3,4,9) true []),
  .common (.triangle (1,3,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (2,5,6) true []),
  .common (.triangle (0,5,7) true []),
  .common (.triangle (0,2,9) true [5]),
  .common (.quad (0,2,7,6) [5])]

private def termsRULpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULpp.txt"

def boundListRULpp : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (317/1000,11/25), (21/200,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULpp (i : ℕ) : ℚ × ℚ := (boundListRULpp)[i]?.getD (0,1)

theorem widthRULpp (i : ℕ) : (boundsRULpp i).1 < (boundsRULpp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULpp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULpp,he]

theorem rowRULpp_false {z : ℕ → ℝ} (hb : Box boundsRULpp z)
    (hn : ∀ f ∈ factorsRULpp, 0 ≤ (f.expr .RUL boundsRULpp).eval (unitCoordinates boundsRULpp z)) : False := by
  apply TableCertificate.row_false (factorsRULpp.map (Factor.expr .RUL boundsRULpp)) termsRULpp
    (by decide +kernel) (unitCoordinates boundsRULpp z) (unit_mem hb widthRULpp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRLU : List Factor := [
  .common (.affine 0),
  .common (.side true false 8),
  .common (.affine 1),
  .drop true 9 [5,6],
  .common (.affine 2),
  .common (.affine 30),
  .common (.affine 5),
  .common (.affine 23),
  .common (.affine 12),
  .common (.affine 21),
  .common (.affine 17),
  .common (.affine 20),
  .common (.affine 22),
  .common (.affine 33),
  .common (.triangle (0,2,4) true []),
  .drop false 8 [9],
  .common (.affine 28),
  .drop true 8 [5,6],
  .common (.affine 29),
  .common (.side true true 8),
  .common (.affine 4),
  .common (.affine 16),
  .common (.affine 7),
  .common (.affine 10),
  .affineSum 0,
  .common (.side false false 7),
  .common (.affine 24),
  .common (.affine 18),
  .common (.affine 27),
  .common (.side false true 7),
  .common (.affine 6),
  .common (.affine 19),
  .common (.affine 3),
  .drop false 7 [6],
  .common (.affine 8),
  .common (.affine 31),
  .common (.affine 9),
  .common (.affine 26),
  .common (.triangle (0,1,3) false []),
  .common (.affine 14),
  .common (.affine 32),
  .common (.affine 35),
  .common (.affine 34),
  .common (.affine 25),
  .upperQuad 7,
  .upperQuad 8,
  .common (.triangle (0,1,4) false []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (1,4,7) false []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (3,4,7) true []),
  .common (.triangle (2,4,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (1,4,8) true []),
  .common (.triangle (1,5,8) true []),
  .common (.triangle (1,2,9) true []),
  .common (.triangle (1,4,9) false []),
  .common (.triangle (0,7,8) true []),
  .common (.triangle (0,7,9) true []),
  .common (.triangle (0,8,9) true []),
  .common (.triangle (1,7,8) true []),
  .common (.triangle (1,8,9) false []),
  .common (.triangle (4,8,9) true []),
  .common (.triangle (0,2,9) true [5,6]),
  .common (.quad (0,2,4,1) [5,6,9]),
  .common (.quad (0,4,8,1) [9]),
  .common (.quad (0,5,9,1) [6]),
  .common (.quad (0,7,8,9) [6])]

private def termsRLU : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RLU.txt"

def boundListRLU : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (447/500,1), (21/200,11/25), (317/1000,11/25), (447/500,1), (21/200,907/1000), (197/250,907/1000)]

def boundsRLU (i : ℕ) : ℚ × ℚ := (boundListRLU)[i]?.getD (0,1)

theorem widthRLU (i : ℕ) : (boundsRLU i).1 < (boundsRLU i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRLU[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRLU,he]

theorem rowRLU_false {z : ℕ → ℝ} (hb : Box boundsRLU z)
    (hn : ∀ f ∈ factorsRLU, 0 ≤ (f.expr .RLU boundsRLU).eval (unitCoordinates boundsRLU z)) : False := by
  apply TableCertificate.row_false (factorsRLU.map (Factor.expr .RLU boundsRLU)) termsRLU
    (by decide +kernel) (unitCoordinates boundsRLU z) (unit_mem hb widthRLU)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
