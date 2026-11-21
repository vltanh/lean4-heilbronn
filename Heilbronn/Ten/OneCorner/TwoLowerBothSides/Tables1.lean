module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Factors
meta import Heilbronn.Common.DataReader

@[expose] public section

namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cover SignTrace
open TwoLowerSideTop (Endpoints Box unitCoordinates unit_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def factorsURL : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 21),
  .common (.affine 3),
  .common (.affine 5),
  .common (.affine 8),
  .common (.side false false 8),
  .common (.side false true 8),
  .common (.affine 23),
  .common (.affine 26),
  .common (.affine 27),
  .common (.affine 28),
  .drop true 9 [5],
  .common (.affine 2),
  .common (.affine 9),
  .common (.affine 16),
  .drop false 8 [5,6],
  .common (.affine 4),
  .common (.affine 20),
  .common (.affine 12),
  .drop true 8 [7],
  .common (.triangle (0,2,4) true []),
  .affineSum 0,
  .common (.affine 17),
  .common (.affine 31),
  .common (.affine 30),
  .common (.side true true 9),
  .common (.triangle (0,1,3) false []),
  .common (.affine 18),
  .common (.affine 6),
  .common (.affine 29),
  .drop false 7 [5,6],
  .common (.affine 14),
  .common (.affine 22),
  .common (.affine 32),
  .common (.affine 33),
  .common (.affine 34),
  .common .lower,
  .center,
  .common (.triangle (1,3,5) false []),
  .common (.triangle (0,1,7) false []),
  .common (.triangle (1,2,7) true []),
  .common (.triangle (2,3,8) false []),
  .common (.triangle (2,5,8) false []),
  .common (.triangle (0,7,8) true []),
  .common (.triangle (0,6,8) false []),
  .common (.triangle (2,7,8) false []),
  .common (.triangle (3,7,8) true []),
  .common (.triangle (0,1,7) false [5,6]),
  .common (.triangle (2,5,8) false [7]),
  .common (.quad (0,7,8,1) [5,6])]

private def termsURL : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/URL.txt"

def boundListURL : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (21/200,669/1000), (197/250,907/1000), (21/200,907/1000), (447/500,1), (317/1000,11/25), (21/200,11/25), (447/500,1)]

def boundsURL (i : ℕ) : ℚ × ℚ := (boundListURL)[i]?.getD (0,1)

theorem widthURL (i : ℕ) : (boundsURL i).1 < (boundsURL i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListURL[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsURL,he]

theorem rowURL_false {z : ℕ → ℝ} (hb : Box boundsURL z)
    (hn : ∀ f ∈ factorsURL, 0 ≤ (f.expr .URL boundsURL).eval (unitCoordinates boundsURL z)) : False := by
  apply TableCertificate.row_false (factorsURL.map (Factor.expr .URL boundsURL)) termsURL
    (by decide +kernel) (unitCoordinates boundsURL z) (unit_mem hb widthURL)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULmmm : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 25),
  .common (.affine 6),
  .common (.affine 27),
  .common (.affine 7),
  .common (.affine 24),
  .common (.affine 12),
  .affineSum 1,
  .common (.affine 17),
  .common (.affine 26),
  .common (.affine 22),
  .common (.affine 23),
  .common (.side false false 7),
  .common (.affine 28),
  .common (.affine 2),
  .common (.affine 3),
  .common (.affine 19),
  .common (.affine 4),
  .common (.affine 10),
  .common (.affine 8),
  .common (.affine 33),
  .drop false 7 [5,6],
  .drop false 8 [5,6],
  .common (.affine 14),
  .common (.affine 15),
  .common (.affine 32),
  .common (.side true true 9),
  .common (.affine 16),
  .common (.affine 18),
  .common (.affine 30),
  .drop true 9 [5],
  .common (.affine 29),
  .common (.affine 34),
  .common (.affine 21),
  .affineSum 0,
  .common (.affine 20),
  .common (.affine 36),
  .common (.affine 5),
  .common (.affine 11),
  .affineSum 2,
  .common (.affine 31),
  .common (.triangle (0,2,4) true []),
  .common (.affine 9),
  .common (.affine 13),
  .common (.affine 35),
  .common (.triangle (0,1,3) false []),
  .common (.side true false 9),
  .common (.side false true 7),
  .common .fan,
  .center,
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (0,1,5) false []),
  .common (.triangle (0,2,5) true []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (2,3,6) true []),
  .common (.triangle (0,2,7) true []),
  .common (.triangle (1,2,7) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (1,5,7) true []),
  .common (.triangle (1,2,8) true []),
  .common (.triangle (2,3,8) true []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (1,2,9) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (1,5,9) true []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (0,7,8) true []),
  .common (.triangle (5,7,9) true []),
  .common (.triangle (2,5,6) false []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,5,8) false []),
  .common (.triangle (2,7,8) true []),
  .common (.triangle (3,7,8) false []),
  .common (.triangle (5,6,9) false []),
  .common (.triangle (5,6,7) false []),
  .common (.triangle (6,7,8) true []),
  .common (.triangle (5,7,8) true []),
  .common (.triangle (0,1,8) false [5,6]),
  .common (.triangle (0,2,6) true [5]),
  .common (.triangle (0,2,9) true [5]),
  .common (.triangle (0,6,8) false [5]),
  .common (.quad (0,2,3,9) [5]),
  .common (.quad (0,7,8,6) [5])]

private def termsRULmmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULmmm.txt"

def boundListRULmmm : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (317/1000,669/1000), (447/500,1), (21/200,11/25), (197/250,907/1000), (21/200,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULmmm (i : ℕ) : ℚ × ℚ := (boundListRULmmm)[i]?.getD (0,1)

theorem widthRULmmm (i : ℕ) : (boundsRULmmm i).1 < (boundsRULmmm i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULmmm[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULmmm,he]

theorem rowRULmmm_false {z : ℕ → ℝ} (hb : Box boundsRULmmm z)
    (hn : ∀ f ∈ factorsRULmmm, 0 ≤ (f.expr .RUL boundsRULmmm).eval (unitCoordinates boundsRULmmm z)) : False := by
  apply TableCertificate.row_false (factorsRULmmm.map (Factor.expr .RUL boundsRULmmm)) termsRULmmm
    (by decide +kernel) (unitCoordinates boundsRULmmm z) (unit_mem hb widthRULmmm)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULmmpmm : List Factor := [
  .common (.affine 0),
  .common (.affine 9),
  .common (.affine 21),
  .common (.affine 23),
  .common (.affine 12),
  .common (.side false false 7),
  .common (.affine 14),
  .common (.affine 25),
  .common (.affine 17),
  .common (.affine 24),
  .common (.side true true 9),
  .common (.affine 30),
  .common (.affine 32),
  .common (.side true false 9),
  .common (.affine 29),
  .common (.affine 1),
  .common (.affine 3),
  .common (.affine 8),
  .common (.affine 6),
  .common (.affine 7),
  .common (.affine 31),
  .common (.affine 33),
  .affineSum 2,
  .common (.affine 26),
  .common (.affine 28),
  .common (.affine 27),
  .common (.triangle (0,2,4) true []),
  .drop true 8 [5],
  .affineSum 1,
  .common (.affine 2),
  .common (.affine 5),
  .common (.affine 20),
  .common (.affine 10),
  .common (.affine 34),
  .affineSum 0,
  .common (.affine 11),
  .drop true 9 [5],
  .common (.affine 4),
  .common (.affine 19),
  .common (.affine 16),
  .common (.affine 18),
  .drop false 7 [5,6],
  .drop false 8 [6],
  .drop false 9 [6],
  .common (.triangle (0,1,3) false [6]),
  .common (.affine 36),
  .common (.affine 15),
  .common (.side false true 7),
  .common (.triangle (0,1,3) false []),
  .common (.affine 22),
  .common (.affine 35),
  .common .lower,
  .common .fan,
  .center,
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (0,1,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (0,1,8) false []),
  .common (.triangle (3,4,8) true []),
  .common (.triangle (1,6,8) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (3,4,9) true []),
  .common (.triangle (2,6,9) false []),
  .common (.triangle (4,5,9) false []),
  .common (.triangle (2,5,6) false []),
  .common (.triangle (0,5,7) false []),
  .common (.affine 13),
  .common (.triangle (0,6,9) false []),
  .common (.triangle (1,8,9) true []),
  .common (.triangle (5,6,9) false []),
  .common (.triangle (5,6,7) false []),
  .common (.triangle (4,5,6) false []),
  .common (.triangle (0,1,9) false [6])]

private def termsRULmmpmm : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULmmpmm.txt"

def boundListRULmmpmm : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (317/1000,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (317/1000,11/25), (447/500,1)]

def boundsRULmmpmm (i : ℕ) : ℚ × ℚ := (boundListRULmmpmm)[i]?.getD (0,1)

theorem widthRULmmpmm (i : ℕ) : (boundsRULmmpmm i).1 < (boundsRULmmpmm i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULmmpmm[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULmmpmm,he]

theorem rowRULmmpmm_false {z : ℕ → ℝ} (hb : Box boundsRULmmpmm z)
    (hn : ∀ f ∈ factorsRULmmpmm, 0 ≤ (f.expr .RUL boundsRULmmpmm).eval (unitCoordinates boundsRULmmpmm z)) : False := by
  apply TableCertificate.row_false (factorsRULmmpmm.map (Factor.expr .RUL boundsRULmmpmm)) termsRULmmpmm
    (by decide +kernel) (unitCoordinates boundsRULmmpmm z) (unit_mem hb widthRULmmpmm)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULmmpmp : List Factor := [
  .common (.affine 0),
  .common (.affine 28),
  .common (.affine 1),
  .common (.side false false 7),
  .common (.affine 3),
  .common (.affine 15),
  .common (.affine 4),
  .common (.affine 14),
  .common (.affine 17),
  .common (.affine 16),
  .common (.affine 29),
  .common (.affine 31),
  .common (.affine 6),
  .common (.affine 8),
  .common (.affine 30),
  .drop false 7 [5,6],
  .common (.affine 2),
  .common (.affine 18),
  .common (.triangle (0,1,3) false []),
  .common (.affine 5),
  .common (.side false true 7),
  .common (.affine 7),
  .affineSum 2,
  .common (.affine 12),
  .affineSum 1,
  .common (.affine 10),
  .common (.affine 24),
  .common (.affine 27),
  .drop true 9 [5,6],
  .common (.affine 26),
  .common (.affine 33),
  .common (.triangle (0,2,4) true []),
  .common (.side true true 9),
  .common (.affine 35),
  .common (.affine 19),
  .common (.affine 32),
  .common (.affine 9),
  .common (.affine 11),
  .common (.affine 25),
  .common (.affine 13),
  .common (.side true false 9),
  .common (.affine 34),
  .common (.affine 36),
  .center,
  .upperQuad 7,
  .common (.triangle (1,5,6) false []),
  .common (.triangle (0,2,6) true []),
  .common (.triangle (3,4,6) true []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (2,5,9) false []),
  .common (.triangle (1,6,9) true []),
  .common (.triangle (2,6,9) false []),
  .common (.triangle (4,6,9) false []),
  .common (.triangle (3,6,9) false []),
  .common (.triangle (2,5,6) false []),
  .common (.affine 23),
  .drop true 8 [5],
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (0,2,6) true [5]),
  .common (.triangle (0,5,9) true [6]),
  .common (.triangle (0,6,7) false [5]),
  .common (.quad (0,5,9,1) [6]),
  .common (.quad (0,2,7,6) [5])]

private def termsRULmmpmp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULmmpmp.txt"

def boundListRULmmpmp : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (317/1000,669/1000), (447/500,1), (21/200,11/25), (317/1000,907/1000), (317/1000,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULmmpmp (i : ℕ) : ℚ × ℚ := (boundListRULmmpmp)[i]?.getD (0,1)

theorem widthRULmmpmp (i : ℕ) : (boundsRULmmpmp i).1 < (boundsRULmmpmp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULmmpmp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULmmpmp,he]

theorem rowRULmmpmp_false {z : ℕ → ℝ} (hb : Box boundsRULmmpmp z)
    (hn : ∀ f ∈ factorsRULmmpmp, 0 ≤ (f.expr .RUL boundsRULmmpmp).eval (unitCoordinates boundsRULmmpmp z)) : False := by
  apply TableCertificate.row_false (factorsRULmmpmp.map (Factor.expr .RUL boundsRULmmpmp)) termsRULmmpmp
    (by decide +kernel) (unitCoordinates boundsRULmmpmp z) (unit_mem hb widthRULmmpmp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

def factorsRULmmpp : List Factor := [
  .common (.affine 0),
  .common (.affine 1),
  .common (.affine 2),
  .common (.affine 3),
  .common (.affine 12),
  .common (.affine 9),
  .common (.affine 36),
  .common (.affine 10),
  .common (.affine 25),
  .common (.affine 13),
  .common (.affine 27),
  .common (.affine 17),
  .common (.affine 24),
  .common (.affine 26),
  .common (.affine 28),
  .common (.affine 31),
  .common (.affine 30),
  .common (.side false false 7),
  .common (.affine 5),
  .common (.affine 20),
  .common (.affine 22),
  .common (.affine 16),
  .common (.affine 32),
  .common (.affine 18),
  .affineSum 0,
  .common (.affine 21),
  .common (.side true true 9),
  .common (.affine 23),
  .common (.affine 35),
  .drop false 7 [5,6],
  .drop true 9 [5,6],
  .common (.affine 33),
  .common (.affine 34),
  .drop true 8 [5,6],
  .common (.affine 4),
  .common (.affine 6),
  .common (.affine 7),
  .common (.affine 8),
  .common (.affine 14),
  .common (.triangle (0,2,4) true []),
  .common (.triangle (0,1,3) false []),
  .common (.affine 19),
  .affineSum 1,
  .affineSum 2,
  .common (.side false true 7),
  .common (.affine 29),
  .common (.affine 15),
  .common (.affine 11),
  .common (.side true false 9),
  .common (.triangle (1,2,4) true []),
  .common (.triangle (0,5,6) true []),
  .common (.triangle (1,5,6) false []),
  .common (.triangle (0,1,5) false []),
  .common (.triangle (0,1,6) false []),
  .common (.triangle (1,2,6) false []),
  .common (.triangle (2,3,7) false []),
  .common (.triangle (2,4,7) false []),
  .common (.triangle (2,5,7) false []),
  .common (.triangle (0,1,8) false []),
  .common (.triangle (1,2,8) true []),
  .common (.triangle (1,4,8) false []),
  .common (.triangle (1,6,8) true []),
  .common (.triangle (1,4,9) true []),
  .common (.triangle (1,3,9) true []),
  .common (.triangle (0,8,9) true []),
  .common (.triangle (2,5,6) false []),
  .common (.triangle (0,5,7) false []),
  .common (.triangle (0,6,8) true []),
  .common (.triangle (0,6,9) true []),
  .common (.triangle (1,8,9) true []),
  .common (.triangle (4,8,9) false []),
  .common (.triangle (5,6,8) false []),
  .common (.triangle (5,6,9) false []),
  .common (.triangle (5,8,9) true []),
  .common (.triangle (0,2,6) true [5]),
  .common (.triangle (0,6,7) false [5]),
  .common (.triangle (0,7,8) true [5,6]),
  .common (.quad (0,5,8,1) [6]),
  .common (.quad (0,2,3,9) [5,6]),
  .common (.quad (0,2,7,6) [5]),
  .common (.quad (0,5,8,9) [6])]

private def termsRULmmpp : List (ℤ × List ℕ) :=
  term_rows% "../../Data/TwoLowerBothSides/RULmmpp.txt"

def boundListRULmmpp : List (ℚ × ℚ) := [(197/250,22/25), (197/250,22/25), (557/1000,22/25), (557/1000,22/25), (317/1000,669/1000), (21/200,229/500), (21/200,229/500), (317/1000,669/1000), (447/500,1), (21/200,11/25), (21/200,907/1000), (197/250,907/1000), (21/200,11/25), (447/500,1)]

def boundsRULmmpp (i : ℕ) : ℚ × ℚ := (boundListRULmmpp)[i]?.getD (0,1)

theorem widthRULmmpp (i : ℕ) : (boundsRULmmpp i).1 < (boundsRULmmpp i).2 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide +kernel
  · have he : boundListRULmmpp[i]? = none := List.getElem?_eq_none (by
      change 14 ≤ i
      omega)
    simp [boundsRULmmpp,he]

theorem rowRULmmpp_false {z : ℕ → ℝ} (hb : Box boundsRULmmpp z)
    (hn : ∀ f ∈ factorsRULmmpp, 0 ≤ (f.expr .RUL boundsRULmmpp).eval (unitCoordinates boundsRULmmpp z)) : False := by
  apply TableCertificate.row_false (factorsRULmmpp.map (Factor.expr .RUL boundsRULmmpp)) termsRULmmpp
    (by decide +kernel) (unitCoordinates boundsRULmmpp z) (unit_mem hb widthRULmmpp)
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact hn f hf

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
