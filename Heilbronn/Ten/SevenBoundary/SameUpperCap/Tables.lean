module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Factors
meta import Heilbronn.Common.DataReader

/-! The five rational sums of `N7_SAME_UPPER_CAP.md`. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Factors in row R1 of the manuscript. -/
def factorsR1 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 4 6, -- AEG+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor false 0 6 8, -- AGX-
  triangleFactor false 0 7 8, -- AHX-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 6 8, -- BGX+
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 6 8, -- CGX+
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor false 4 7 8, -- EHX-
  leftEarFactor, -- EL
  endpointFactor, -- EP
  rightEarFactor, -- ER
  triangleFactor true 5 6 8, -- FGX+
  triangleFactor false 5 7 8, -- FHX-
  triangleFactor true 6 7 8, -- GHX+
  affineFactor 0, -- L0
  affineFactor 1, -- L1
  affineFactor 10, -- L10
  affineFactor 11, -- L11
  affineFactor 12, -- L12
  affineFactor 13, -- L13
  affineFactor 14, -- L14
  affineFactor 15, -- L15
  affineFactor 17, -- L17
  affineFactor 18, -- L18
  affineFactor 19, -- L19
  affineFactor 2, -- L2
  affineFactor 20, -- L20
  affineFactor 21, -- L21
  affineFactor 23, -- L23
  affineFactor 24, -- L24
  affineFactor 25, -- L25
  affineFactor 26, -- L26
  affineFactor 27, -- L27
  affineFactor 28, -- L28
  affineFactor 29, -- L29
  affineFactor 3, -- L3
  affineFactor 30, -- L30
  affineFactor 33, -- L33
  affineFactor 34, -- L34
  affineFactor 4, -- L4
  affineFactor 5, -- L5
  affineFactor 6, -- L6
  affineFactor 7, -- L7
  affineFactor 9] -- L9

private def weightsR1 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SameUpperCap/R1.txt"

/-- The 113 printed terms in row R1 give a contradiction. -/
theorem rowR1_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsR1, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsR1 weightsR1 (by decide +kernel) z hz h

/-- Factors in row R2 of the manuscript. -/
def factorsR2 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 2 5, -- ACF+
  triangleFactor true 0 2 7, -- ACH+
  triangleFactor true 0 3 8, -- ADX+
  triangleFactor true 0 5 8, -- AFX+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor false 0 6 8, -- AGX-
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 2 5, -- BCF+
  triangleFactor true 1 2 7, -- BCH+
  triangleFactor true 1 2 8, -- BCX+
  triangleFactor false 1 6 8, -- BGX-
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 6 8, -- CGX+
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor false 4 7 8, -- EHX-
  endpointFactor, -- EP
  triangleFactor false 5 7 8, -- FHX-
  triangleFactor true 6 7 8, -- GHX+
  affineFactor 0, -- L0
  affineFactor 11, -- L11
  affineFactor 12, -- L12
  affineFactor 13, -- L13
  affineFactor 14, -- L14
  affineFactor 15, -- L15
  affineFactor 16, -- L16
  affineFactor 17, -- L17
  affineFactor 18, -- L18
  affineFactor 19, -- L19
  affineFactor 2, -- L2
  affineFactor 20, -- L20
  affineFactor 21, -- L21
  affineFactor 22, -- L22
  affineFactor 23, -- L23
  affineFactor 25, -- L25
  affineFactor 26, -- L26
  affineFactor 27, -- L27
  affineFactor 28, -- L28
  affineFactor 29, -- L29
  affineFactor 3, -- L3
  affineFactor 30, -- L30
  affineFactor 31, -- L31
  affineFactor 32, -- L32
  affineFactor 33, -- L33
  affineFactor 34, -- L34
  affineFactor 5, -- L5
  affineFactor 6, -- L6
  affineFactor 9] -- L9

private def weightsR2 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SameUpperCap/R2.txt"

/-- The 98 printed terms in row R2 give a contradiction. -/
theorem rowR2_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsR2, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsR2 weightsR2 (by decide +kernel) z hz h

/-- Factors in row R3 of the manuscript. -/
def factorsR3 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 5 8, -- AFX+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 3 8, -- CDX+
  triangleFactor true 2 5 8, -- CFX+
  triangleFactor false 2 6 8, -- CGX-
  capFactor, -- C_FGH
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 4 6, -- DEG+
  triangleFactor true 3 4 8, -- DEX+
  triangleFactor true 3 6 8, -- DGX+
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 6 8, -- EGX+
  triangleFactor false 4 7 8, -- EHX-
  endpointFactor, -- EP
  triangleFactor true 5 6 8, -- FGX+
  triangleFactor false 5 7 8, -- FHX-
  affineFactor 0, -- L0
  affineFactor 10, -- L10
  affineFactor 11, -- L11
  affineFactor 12, -- L12
  affineFactor 14, -- L14
  affineFactor 15, -- L15
  affineFactor 16, -- L16
  affineFactor 17, -- L17
  affineFactor 18, -- L18
  affineFactor 19, -- L19
  affineFactor 2, -- L2
  affineFactor 20, -- L20
  affineFactor 21, -- L21
  affineFactor 22, -- L22
  affineFactor 23, -- L23
  affineFactor 24, -- L24
  affineFactor 25, -- L25
  affineFactor 27, -- L27
  affineFactor 29, -- L29
  affineFactor 30, -- L30
  affineFactor 31, -- L31
  affineFactor 32, -- L32
  affineFactor 33, -- L33
  affineFactor 34, -- L34
  affineFactor 35, -- L35
  affineFactor 4, -- L4
  affineFactor 5, -- L5
  affineFactor 6, -- L6
  affineFactor 7, -- L7
  affineFactor 8, -- L8
  affineFactor 9] -- L9

private def weightsR3 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SameUpperCap/R3.txt"

/-- The 99 printed terms in row R3 give a contradiction. -/
theorem rowR3_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsR3, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsR3 weightsR3 (by decide +kernel) z hz h

/-- Factors in row R4 of the manuscript. -/
def factorsR4 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 1 2 3, -- BCD+
  triangleFactor true 1 4 7, -- BEH+
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 5 8, -- CFX+
  capFactor, -- C_FGH
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 4 8, -- DEX+
  triangleFactor false 3 6 8, -- DGX-
  triangleFactor true 4 5 6, -- EFG+
  triangleFactor true 4 5 8, -- EFX+
  triangleFactor true 4 6 8, -- EGX+
  triangleFactor true 5 6 8, -- FGX+
  triangleFactor false 5 7 8, -- FHX-
  affineFactor 0, -- L0
  affineFactor 1, -- L1
  affineFactor 10, -- L10
  affineFactor 11, -- L11
  affineFactor 12, -- L12
  affineFactor 13, -- L13
  affineFactor 14, -- L14
  affineFactor 15, -- L15
  affineFactor 16, -- L16
  affineFactor 17, -- L17
  affineFactor 18, -- L18
  affineFactor 19, -- L19
  affineFactor 2, -- L2
  affineFactor 20, -- L20
  affineFactor 21, -- L21
  affineFactor 22, -- L22
  affineFactor 23, -- L23
  affineFactor 24, -- L24
  affineFactor 25, -- L25
  affineFactor 26, -- L26
  affineFactor 27, -- L27
  affineFactor 29, -- L29
  affineFactor 30, -- L30
  affineFactor 31, -- L31
  affineFactor 32, -- L32
  affineFactor 33, -- L33
  affineFactor 34, -- L34
  affineFactor 35, -- L35
  affineFactor 4, -- L4
  affineFactor 5, -- L5
  affineFactor 6, -- L6
  affineFactor 7, -- L7
  affineFactor 8, -- L8
  affineFactor 9] -- L9

private def weightsR4 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SameUpperCap/R4.txt"

/-- The 128 printed terms in row R4 give a contradiction. -/
theorem rowR4_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsR4, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsR4 weightsR4 (by decide +kernel) z hz h

/-- Factors in row R5 of the manuscript. -/
def factorsR5 : List Expr := [
  triangleFactor true 0 1 2, -- ABC+
  triangleFactor true 0 1 7, -- ABH+
  triangleFactor true 0 5 8, -- AFX+
  triangleFactor true 0 6 7, -- AGH+
  triangleFactor true 1 5 8, -- BFX+
  triangleFactor true 2 3 4, -- CDE+
  triangleFactor true 2 4 5, -- CEF+
  triangleFactor true 2 5 8, -- CFX+
  triangleFactor false 2 6 8, -- CGX-
  capFactor, -- C_FGH
  triangleFactor true 3 4 5, -- DEF+
  triangleFactor true 3 5 8, -- DFX+
  triangleFactor false 3 6 8, -- DGX-
  triangleFactor false 4 6 8, -- EGX-
  leftEarFactor, -- EL
  triangleFactor true 5 6 8, -- FGX+
  triangleFactor false 5 7 8, -- FHX-
  triangleFactor true 6 7 8, -- GHX+
  affineFactor 0, -- L0
  affineFactor 10, -- L10
  affineFactor 11, -- L11
  affineFactor 12, -- L12
  affineFactor 13, -- L13
  affineFactor 14, -- L14
  affineFactor 15, -- L15
  affineFactor 16, -- L16
  affineFactor 17, -- L17
  affineFactor 18, -- L18
  affineFactor 19, -- L19
  affineFactor 2, -- L2
  affineFactor 20, -- L20
  affineFactor 21, -- L21
  affineFactor 22, -- L22
  affineFactor 23, -- L23
  affineFactor 24, -- L24
  affineFactor 25, -- L25
  affineFactor 27, -- L27
  affineFactor 28, -- L28
  affineFactor 29, -- L29
  affineFactor 30, -- L30
  affineFactor 31, -- L31
  affineFactor 32, -- L32
  affineFactor 33, -- L33
  affineFactor 34, -- L34
  affineFactor 35, -- L35
  affineFactor 4, -- L4
  affineFactor 5, -- L5
  affineFactor 6, -- L6
  affineFactor 7, -- L7
  affineFactor 8] -- L8

private def weightsR5 : List (ℤ × List ℕ) :=
  term_rows% "../../Data/SameUpperCap/R5.txt"

/-- The 85 printed terms in row R5 give a contradiction. -/
theorem rowR5_false (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ factorsR5, 0 ≤ e.eval z) : False :=
  TableCertificate.row_false factorsR5 weightsR5 (by decide +kernel) z hz h

end Heilbronn.Ten.SevenBoundary.SameUpperCap
