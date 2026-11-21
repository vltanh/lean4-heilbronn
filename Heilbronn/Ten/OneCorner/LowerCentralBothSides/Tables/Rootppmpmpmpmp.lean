module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks2
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks3
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks4
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks5
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks6
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks7
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks8
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks9
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks10
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks11
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks12
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks13
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks14
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpmp.Checks15

/-! Exact signed and affine deductions for rootppmpmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt ScalarEnd)
open LowerCentralThreeCaps (containsBox containsBox_sound)
open CentralPairThreeCaps (CoordinateBound CoordinateCertificate RecordsHold Combination emptyBox emptyBox_sound)
open TwoLowerCentralTwoTop (pluckerConflict pluckerConflict_false)

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

theorem recordsRootppmpmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpmp) : RecordsHold A recordsRootppmpmpmpmp := by
  have hsigns := signsRootppmpmpmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmpmpmp_sound S hp) (ancestorsRootppmpmpmpmp_sound S hp) seedsRootppmpmpmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 12) :=
    S.run_area hsigns hbase areaRootppmpmpmpmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 24) :=
    S.run_area hsigns h0 areaRootppmpmpmpmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 36) :=
    S.run_area hsigns h1 areaRootppmpmpmpmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 48) :=
    S.run_area hsigns h2 areaRootppmpmpmpmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 60) :=
    S.run_area hsigns h3 areaRootppmpmpmpmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 72) :=
    S.run_area hsigns h4 areaRootppmpmpmpmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 84) :=
    S.run_area hsigns h5 areaRootppmpmpmpmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 96) :=
    S.run_area hsigns h6 areaRootppmpmpmpmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 108) :=
    S.run_area hsigns h7 areaRootppmpmpmpmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 120) :=
    S.run_area hsigns h8 areaRootppmpmpmpmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 132) :=
    S.run_area hsigns h9 areaRootppmpmpmpmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 144) :=
    S.run_area hsigns h10 areaRootppmpmpmpmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 156) :=
    S.run_area hsigns h11 areaRootppmpmpmpmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 168) :=
    S.run_area hsigns h12 areaRootppmpmpmpmpSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 180) :=
    S.run_area hsigns h13 areaRootppmpmpmpmpSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 192) :=
    S.run_area hsigns h14 areaRootppmpmpmpmpSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 204) :=
    S.run_area hsigns h15 areaRootppmpmpmpmpSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 216) :=
    S.run_area hsigns h16 areaRootppmpmpmpmpSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 228) :=
    S.run_area hsigns h17 areaRootppmpmpmpmpSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 240) :=
    S.run_area hsigns h18 areaRootppmpmpmpmpSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 252) :=
    S.run_area hsigns h19 areaRootppmpmpmpmpSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 264) :=
    S.run_area hsigns h20 areaRootppmpmpmpmpSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 276) :=
    S.run_area hsigns h21 areaRootppmpmpmpmpSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 288) :=
    S.run_area hsigns h22 areaRootppmpmpmpmpSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 300) :=
    S.run_area hsigns h23 areaRootppmpmpmpmpSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 312) :=
    S.run_area hsigns h24 areaRootppmpmpmpmpSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 324) :=
    S.run_area hsigns h25 areaRootppmpmpmpmpSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 336) :=
    S.run_area hsigns h26 areaRootppmpmpmpmpSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 348) :=
    S.run_area hsigns h27 areaRootppmpmpmpmpSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 360) :=
    S.run_area hsigns h28 areaRootppmpmpmpmpSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 372) :=
    S.run_area hsigns h29 areaRootppmpmpmpmpSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 384) :=
    S.run_area hsigns h30 areaRootppmpmpmpmpSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 396) :=
    S.run_area hsigns h31 areaRootppmpmpmpmpSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 408) :=
    S.run_area hsigns h32 areaRootppmpmpmpmpSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 420) :=
    S.run_area hsigns h33 areaRootppmpmpmpmpSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 432) :=
    S.run_area hsigns h34 areaRootppmpmpmpmpSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 444) :=
    S.run_area hsigns h35 areaRootppmpmpmpmpSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 456) :=
    S.run_area hsigns h36 areaRootppmpmpmpmpSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 468) :=
    S.run_area hsigns h37 areaRootppmpmpmpmpSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 480) :=
    S.run_area hsigns h38 areaRootppmpmpmpmpSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 492) :=
    S.run_area hsigns h39 areaRootppmpmpmpmpSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 504) :=
    S.run_area hsigns h40 areaRootppmpmpmpmpSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 516) :=
    S.run_area hsigns h41 areaRootppmpmpmpmpSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 528) :=
    S.run_area hsigns h42 areaRootppmpmpmpmpSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 540) :=
    S.run_area hsigns h43 areaRootppmpmpmpmpSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 552) :=
    S.run_area hsigns h44 areaRootppmpmpmpmpSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 564) :=
    S.run_area hsigns h45 areaRootppmpmpmpmpSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 576) :=
    S.run_area hsigns h46 areaRootppmpmpmpmpSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 588) :=
    S.run_area hsigns h47 areaRootppmpmpmpmpSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 600) :=
    S.run_area hsigns h48 areaRootppmpmpmpmpSlice49
  have h50 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 612) :=
    S.run_area hsigns h49 areaRootppmpmpmpmpSlice50
  have h51 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 624) :=
    S.run_area hsigns h50 areaRootppmpmpmpmpSlice51
  have h52 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 636) :=
    S.run_area hsigns h51 areaRootppmpmpmpmpSlice52
  have h53 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 648) :=
    S.run_area hsigns h52 areaRootppmpmpmpmpSlice53
  have h54 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 660) :=
    S.run_area hsigns h53 areaRootppmpmpmpmpSlice54
  have h55 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 672) :=
    S.run_area hsigns h54 areaRootppmpmpmpmpSlice55
  have h56 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 684) :=
    S.run_area hsigns h55 areaRootppmpmpmpmpSlice56
  have h57 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 696) :=
    S.run_area hsigns h56 areaRootppmpmpmpmpSlice57
  have h58 : RecordsHold A (recordsThrough seedsRootppmpmpmpmp stepsRootppmpmpmpmp 708) :=
    S.run_area hsigns h57 areaRootppmpmpmpmpSlice58
  exact h58

def endRootppmpmpmpmp : ScalarEnd := .interval 789 787

theorem terminalRootppmpmpmpmp_checked : endRootppmpmpmpmp.check tableRootppmpmpmpmp recordsRootppmpmpmpmp = true := by decide +kernel

theorem caseRootppmpmpmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpmpmpmp) : False :=
  S.scalar_end (signsRootppmpmpmpmp_sound S hp) (recordsRootppmpmpmpmp_sound S hp) terminalRootppmpmpmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
