module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables01
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables02
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables03
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables04
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables05
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables06
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables07
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables08
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables09
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables10
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables11
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables12
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables13
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables14
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected.Tables15

/-! The 71 printed polynomial rows in the upper height order. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0
def chart : Fin 71 → Chart := ![chartABC1, chartABC2, chartABC3, chartABC4, chartABC5, chartABC6, chartABC7, chartABC8, chartABC9, chartABC10, chartBCD1, chartBCD2, chartBCD3a, chartBCD3b, chartBCD4, chartBCD5, chartBCD6, chartBCD7, chartBCD8, chartBCD9, chartBCD10, chartCDE1, chartCDE2, chartCDE3a, chartCDE3b, chartCDE4, chartCDE5, chartCDE6, chartCDE7, chartCDE8, chartCDE9, chartCDE10, chartDEF2, chartDEF3, chartDEF4, chartDEF5, chartDEF6, chartDEF7, chartDEF8, chartDEF9, chartDEF10, chartEFG1, chartEFG2, chartEFG3, chartEFG4, chartEFG5, chartEFG6, chartEFG7, chartEFG8, chartEFG9, chartEFG10, chartGHA1, chartGHA2, chartGHA3a, chartGHA3b, chartGHA5, chartGHA6, chartGHA7, chartGHA8, chartGHA9, chartGHA10, chartHAB1, chartHAB2, chartHAB3, chartHAB4, chartHAB5, chartHAB6, chartHAB7, chartHAB8, chartHAB9, chartHAB10]

def trace : Fin 71 → List ArcStep := ![traceABC1, traceABC2, traceABC3, traceABC4, traceABC5, traceABC6, traceABC7, traceABC8, traceABC9, traceABC10, traceBCD1, traceBCD2, traceBCD3a, traceBCD3b, traceBCD4, traceBCD5, traceBCD6, traceBCD7, traceBCD8, traceBCD9, traceBCD10, traceCDE1, traceCDE2, traceCDE3a, traceCDE3b, traceCDE4, traceCDE5, traceCDE6, traceCDE7, traceCDE8, traceCDE9, traceCDE10, traceDEF2, traceDEF3, traceDEF4, traceDEF5, traceDEF6, traceDEF7, traceDEF8, traceDEF9, traceDEF10, traceEFG1, traceEFG2, traceEFG3, traceEFG4, traceEFG5, traceEFG6, traceEFG7, traceEFG8, traceEFG9, traceEFG10, traceGHA1, traceGHA2, traceGHA3a, traceGHA3b, traceGHA5, traceGHA6, traceGHA7, traceGHA8, traceGHA9, traceGHA10, traceHAB1, traceHAB2, traceHAB3, traceHAB4, traceHAB5, traceHAB6, traceHAB7, traceHAB8, traceHAB9, traceHAB10]

def factors : Fin 71 → List Factor := ![factorsABC1, factorsABC2, factorsABC3, factorsABC4, factorsABC5, factorsABC6, factorsABC7, factorsABC8, factorsABC9, factorsABC10, factorsBCD1, factorsBCD2, factorsBCD3a, factorsBCD3b, factorsBCD4, factorsBCD5, factorsBCD6, factorsBCD7, factorsBCD8, factorsBCD9, factorsBCD10, factorsCDE1, factorsCDE2, factorsCDE3a, factorsCDE3b, factorsCDE4, factorsCDE5, factorsCDE6, factorsCDE7, factorsCDE8, factorsCDE9, factorsCDE10, factorsDEF2, factorsDEF3, factorsDEF4, factorsDEF5, factorsDEF6, factorsDEF7, factorsDEF8, factorsDEF9, factorsDEF10, factorsEFG1, factorsEFG2, factorsEFG3, factorsEFG4, factorsEFG5, factorsEFG6, factorsEFG7, factorsEFG8, factorsEFG9, factorsEFG10, factorsGHA1, factorsGHA2, factorsGHA3a, factorsGHA3b, factorsGHA5, factorsGHA6, factorsGHA7, factorsGHA8, factorsGHA9, factorsGHA10, factorsHAB1, factorsHAB2, factorsHAB3, factorsHAB4, factorsHAB5, factorsHAB6, factorsHAB7, factorsHAB8, factorsHAB9, factorsHAB10]

theorem false_of_factors (row : Fin 71) {z : ℕ → ℝ} (hz : (chart row).Box z)
    (h : ∀ f ∈ factors row, 0 ≤ (f.expr (chart row).coord (chart row).affine).eval ((chart row).unitCoordinates z)) :
    False := by
  fin_cases row
  · exact rowABC1_false hz h
  · exact rowABC2_false hz h
  · exact rowABC3_false hz h
  · exact rowABC4_false hz h
  · exact rowABC5_false hz h
  · exact rowABC6_false hz h
  · exact rowABC7_false hz h
  · exact rowABC8_false hz h
  · exact rowABC9_false hz h
  · exact rowABC10_false hz h
  · exact rowBCD1_false hz h
  · exact rowBCD2_false hz h
  · exact rowBCD3a_false hz h
  · exact rowBCD3b_false hz h
  · exact rowBCD4_false hz h
  · exact rowBCD5_false hz h
  · exact rowBCD6_false hz h
  · exact rowBCD7_false hz h
  · exact rowBCD8_false hz h
  · exact rowBCD9_false hz h
  · exact rowBCD10_false hz h
  · exact rowCDE1_false hz h
  · exact rowCDE2_false hz h
  · exact rowCDE3a_false hz h
  · exact rowCDE3b_false hz h
  · exact rowCDE4_false hz h
  · exact rowCDE5_false hz h
  · exact rowCDE6_false hz h
  · exact rowCDE7_false hz h
  · exact rowCDE8_false hz h
  · exact rowCDE9_false hz h
  · exact rowCDE10_false hz h
  · exact rowDEF2_false hz h
  · exact rowDEF3_false hz h
  · exact rowDEF4_false hz h
  · exact rowDEF5_false hz h
  · exact rowDEF6_false hz h
  · exact rowDEF7_false hz h
  · exact rowDEF8_false hz h
  · exact rowDEF9_false hz h
  · exact rowDEF10_false hz h
  · exact rowEFG1_false hz h
  · exact rowEFG2_false hz h
  · exact rowEFG3_false hz h
  · exact rowEFG4_false hz h
  · exact rowEFG5_false hz h
  · exact rowEFG6_false hz h
  · exact rowEFG7_false hz h
  · exact rowEFG8_false hz h
  · exact rowEFG9_false hz h
  · exact rowEFG10_false hz h
  · exact rowGHA1_false hz h
  · exact rowGHA2_false hz h
  · exact rowGHA3a_false hz h
  · exact rowGHA3b_false hz h
  · exact rowGHA5_false hz h
  · exact rowGHA6_false hz h
  · exact rowGHA7_false hz h
  · exact rowGHA8_false hz h
  · exact rowGHA9_false hz h
  · exact rowGHA10_false hz h
  · exact rowHAB1_false hz h
  · exact rowHAB2_false hz h
  · exact rowHAB3_false hz h
  · exact rowHAB4_false hz h
  · exact rowHAB5_false hz h
  · exact rowHAB6_false hz h
  · exact rowHAB7_false hz h
  · exact rowHAB8_false hz h
  · exact rowHAB9_false hz h
  · exact rowHAB10_false hz h

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projected
