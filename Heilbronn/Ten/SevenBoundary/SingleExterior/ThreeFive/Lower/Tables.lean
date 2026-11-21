module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables01
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables02
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables03
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables04
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables05
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables06
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables07
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables08
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables09
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables10
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables11
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables12
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables13
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables14
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables15
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables16
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables17
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables18
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower.Tables19

/-! The 93 printed polynomial rows in the lower height order. -/

@[expose] public section

namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower

open Cover SignTrace
open ArcFactors (Factor)

set_option maxRecDepth 16384
set_option maxHeartbeats 0
def chart : Fin 93 → Chart := ![chartR1, chartR2, chartR3, chartR4, chartR5, chartR6, chartR7, chartR8, chartR9, chartR10, chartR11, chartR12, chartR13, chartR14, chartR15, chartR16, chartR17, chartR18, chartR19, chartR20, chartR21, chartR22, chartR23, chartR24, chartR25, chartR26, chartR27, chartR28, chartR29, chartR30, chartR31, chartR32, chartR33, chartR34, chartR35, chartR36, chartR37, chartR38, chartR39, chartR40, chartR41, chartR42, chartR43, chartR44, chartR45, chartR46, chartR47, chartR48, chartR49, chartR50, chartR51, chartR52, chartR53, chartR54, chartR55, chartR56, chartR57, chartR58, chartR59, chartR60, chartR61, chartR62, chartR63, chartR64, chartR65, chartR66, chartR67, chartR68, chartR69, chartR70, chartR71, chartR72, chartR73, chartR74, chartR75, chartR76, chartR77, chartR78, chartR79, chartR80, chartR81, chartR82, chartR83, chartR84, chartR85, chartR86, chartR87, chartR88, chartR89, chartR90, chartR91, chartR92, chartR93]

def trace : Fin 93 → List ArcStep := ![traceR1, traceR2, traceR3, traceR4, traceR5, traceR6, traceR7, traceR8, traceR9, traceR10, traceR11, traceR12, traceR13, traceR14, traceR15, traceR16, traceR17, traceR18, traceR19, traceR20, traceR21, traceR22, traceR23, traceR24, traceR25, traceR26, traceR27, traceR28, traceR29, traceR30, traceR31, traceR32, traceR33, traceR34, traceR35, traceR36, traceR37, traceR38, traceR39, traceR40, traceR41, traceR42, traceR43, traceR44, traceR45, traceR46, traceR47, traceR48, traceR49, traceR50, traceR51, traceR52, traceR53, traceR54, traceR55, traceR56, traceR57, traceR58, traceR59, traceR60, traceR61, traceR62, traceR63, traceR64, traceR65, traceR66, traceR67, traceR68, traceR69, traceR70, traceR71, traceR72, traceR73, traceR74, traceR75, traceR76, traceR77, traceR78, traceR79, traceR80, traceR81, traceR82, traceR83, traceR84, traceR85, traceR86, traceR87, traceR88, traceR89, traceR90, traceR91, traceR92, traceR93]

def factors : Fin 93 → List Factor := ![factorsR1, factorsR2, factorsR3, factorsR4, factorsR5, factorsR6, factorsR7, factorsR8, factorsR9, factorsR10, factorsR11, factorsR12, factorsR13, factorsR14, factorsR15, factorsR16, factorsR17, factorsR18, factorsR19, factorsR20, factorsR21, factorsR22, factorsR23, factorsR24, factorsR25, factorsR26, factorsR27, factorsR28, factorsR29, factorsR30, factorsR31, factorsR32, factorsR33, factorsR34, factorsR35, factorsR36, factorsR37, factorsR38, factorsR39, factorsR40, factorsR41, factorsR42, factorsR43, factorsR44, factorsR45, factorsR46, factorsR47, factorsR48, factorsR49, factorsR50, factorsR51, factorsR52, factorsR53, factorsR54, factorsR55, factorsR56, factorsR57, factorsR58, factorsR59, factorsR60, factorsR61, factorsR62, factorsR63, factorsR64, factorsR65, factorsR66, factorsR67, factorsR68, factorsR69, factorsR70, factorsR71, factorsR72, factorsR73, factorsR74, factorsR75, factorsR76, factorsR77, factorsR78, factorsR79, factorsR80, factorsR81, factorsR82, factorsR83, factorsR84, factorsR85, factorsR86, factorsR87, factorsR88, factorsR89, factorsR90, factorsR91, factorsR92, factorsR93]

theorem false_of_factors (row : Fin 93) {z : ℕ → ℝ} (hz : (chart row).Box z)
    (h : ∀ f ∈ factors row, 0 ≤ (f.expr (chart row).coord (chart row).affine).eval ((chart row).unitCoordinates z)) :
    False := by
  fin_cases row
  · exact rowR1_false hz h
  · exact rowR2_false hz h
  · exact rowR3_false hz h
  · exact rowR4_false hz h
  · exact rowR5_false hz h
  · exact rowR6_false hz h
  · exact rowR7_false hz h
  · exact rowR8_false hz h
  · exact rowR9_false hz h
  · exact rowR10_false hz h
  · exact rowR11_false hz h
  · exact rowR12_false hz h
  · exact rowR13_false hz h
  · exact rowR14_false hz h
  · exact rowR15_false hz h
  · exact rowR16_false hz h
  · exact rowR17_false hz h
  · exact rowR18_false hz h
  · exact rowR19_false hz h
  · exact rowR20_false hz h
  · exact rowR21_false hz h
  · exact rowR22_false hz h
  · exact rowR23_false hz h
  · exact rowR24_false hz h
  · exact rowR25_false hz h
  · exact rowR26_false hz h
  · exact rowR27_false hz h
  · exact rowR28_false hz h
  · exact rowR29_false hz h
  · exact rowR30_false hz h
  · exact rowR31_false hz h
  · exact rowR32_false hz h
  · exact rowR33_false hz h
  · exact rowR34_false hz h
  · exact rowR35_false hz h
  · exact rowR36_false hz h
  · exact rowR37_false hz h
  · exact rowR38_false hz h
  · exact rowR39_false hz h
  · exact rowR40_false hz h
  · exact rowR41_false hz h
  · exact rowR42_false hz h
  · exact rowR43_false hz h
  · exact rowR44_false hz h
  · exact rowR45_false hz h
  · exact rowR46_false hz h
  · exact rowR47_false hz h
  · exact rowR48_false hz h
  · exact rowR49_false hz h
  · exact rowR50_false hz h
  · exact rowR51_false hz h
  · exact rowR52_false hz h
  · exact rowR53_false hz h
  · exact rowR54_false hz h
  · exact rowR55_false hz h
  · exact rowR56_false hz h
  · exact rowR57_false hz h
  · exact rowR58_false hz h
  · exact rowR59_false hz h
  · exact rowR60_false hz h
  · exact rowR61_false hz h
  · exact rowR62_false hz h
  · exact rowR63_false hz h
  · exact rowR64_false hz h
  · exact rowR65_false hz h
  · exact rowR66_false hz h
  · exact rowR67_false hz h
  · exact rowR68_false hz h
  · exact rowR69_false hz h
  · exact rowR70_false hz h
  · exact rowR71_false hz h
  · exact rowR72_false hz h
  · exact rowR73_false hz h
  · exact rowR74_false hz h
  · exact rowR75_false hz h
  · exact rowR76_false hz h
  · exact rowR77_false hz h
  · exact rowR78_false hz h
  · exact rowR79_false hz h
  · exact rowR80_false hz h
  · exact rowR81_false hz h
  · exact rowR82_false hz h
  · exact rowR83_false hz h
  · exact rowR84_false hz h
  · exact rowR85_false hz h
  · exact rowR86_false hz h
  · exact rowR87_false hz h
  · exact rowR88_false hz h
  · exact rowR89_false hz h
  · exact rowR90_false hz h
  · exact rowR91_false hz h
  · exact rowR92_false hz h
  · exact rowR93_false hz h

end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Lower
