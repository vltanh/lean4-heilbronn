module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables01
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables02
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables03
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables04
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables05
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables06
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables07
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables08
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables09
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables10
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables11
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables12
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tree

/-! The 56 checked polynomial rows for the AH/DE line class. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine

open ArcFactors (Factor)
open Cover SignTrace

set_option maxRecDepth 16384
set_option maxHeartbeats 0
def trace : Fin 56 → List ArcStep := ![traceR01, traceR02, traceR03, traceR04, traceR05, traceR06, traceR07, traceR08, traceR09, traceR10, traceR11, traceR12, traceR13, traceR14, traceR15, traceR16, traceR17, traceR18, traceR19, traceR20, traceR21, traceR22, traceR23, traceR24, traceR25, traceR26, traceR27, traceR28, traceR29, traceR30, traceR31, traceR32, traceR33, traceR34, traceR35, traceR36, traceR37, traceR38, traceR39, traceR40, traceR41, traceR42, traceR43, traceR44, traceR45, traceR46, traceR47, traceR48, traceR49, traceR50, traceR51, traceR52, traceR53, traceR54, traceR55, traceR56]

def factors : Fin 56 → List Factor := ![factorsR01, factorsR02, factorsR03, factorsR04, factorsR05, factorsR06, factorsR07, factorsR08, factorsR09, factorsR10, factorsR11, factorsR12, factorsR13, factorsR14, factorsR15, factorsR16, factorsR17, factorsR18, factorsR19, factorsR20, factorsR21, factorsR22, factorsR23, factorsR24, factorsR25, factorsR26, factorsR27, factorsR28, factorsR29, factorsR30, factorsR31, factorsR32, factorsR33, factorsR34, factorsR35, factorsR36, factorsR37, factorsR38, factorsR39, factorsR40, factorsR41, factorsR42, factorsR43, factorsR44, factorsR45, factorsR46, factorsR47, factorsR48, factorsR49, factorsR50, factorsR51, factorsR52, factorsR53, factorsR54, factorsR55, factorsR56]

theorem false_of_factors (row : Fin 56) {z : ℕ → ℝ} (hz : Box (tight row) z)
    (hf : ∀ f ∈ factors row, 0 ≤ (f.expr (coord (tight row)) (affine (tight row))).eval (unitCoordinates (tight row) z)) : False := by
  fin_cases row
  · exact rowR01_false hz hf
  · exact rowR02_false hz hf
  · exact rowR03_false hz hf
  · exact rowR04_false hz hf
  · exact rowR05_false hz hf
  · exact rowR06_false hz hf
  · exact rowR07_false hz hf
  · exact rowR08_false hz hf
  · exact rowR09_false hz hf
  · exact rowR10_false hz hf
  · exact rowR11_false hz hf
  · exact rowR12_false hz hf
  · exact rowR13_false hz hf
  · exact rowR14_false hz hf
  · exact rowR15_false hz hf
  · exact rowR16_false hz hf
  · exact rowR17_false hz hf
  · exact rowR18_false hz hf
  · exact rowR19_false hz hf
  · exact rowR20_false hz hf
  · exact rowR21_false hz hf
  · exact rowR22_false hz hf
  · exact rowR23_false hz hf
  · exact rowR24_false hz hf
  · exact rowR25_false hz hf
  · exact rowR26_false hz hf
  · exact rowR27_false hz hf
  · exact rowR28_false hz hf
  · exact rowR29_false hz hf
  · exact rowR30_false hz hf
  · exact rowR31_false hz hf
  · exact rowR32_false hz hf
  · exact rowR33_false hz hf
  · exact rowR34_false hz hf
  · exact rowR35_false hz hf
  · exact rowR36_false hz hf
  · exact rowR37_false hz hf
  · exact rowR38_false hz hf
  · exact rowR39_false hz hf
  · exact rowR40_false hz hf
  · exact rowR41_false hz hf
  · exact rowR42_false hz hf
  · exact rowR43_false hz hf
  · exact rowR44_false hz hf
  · exact rowR45_false hz hf
  · exact rowR46_false hz hf
  · exact rowR47_false hz hf
  · exact rowR48_false hz hf
  · exact rowR49_false hz hf
  · exact rowR50_false hz hf
  · exact rowR51_false hz hf
  · exact rowR52_false hz hf
  · exact rowR53_false hz hf
  · exact rowR54_false hz hf
  · exact rowR55_false hz hf
  · exact rowR56_false hz hf

end Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine
