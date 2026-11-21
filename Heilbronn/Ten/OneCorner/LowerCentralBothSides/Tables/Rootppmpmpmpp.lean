module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks2
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks3
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks4
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks5
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks6
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks7
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks8
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks9
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks10
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks11
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks12
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks13
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks14
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks15
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks16
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks17
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmpp.Checks18

/-! Exact signed and affine deductions for rootppmpmpmpp. -/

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

theorem recordsRootppmpmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpp) : RecordsHold A recordsRootppmpmpmpp := by
  have hsigns := signsRootppmpmpmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmpmpp_sound S hp) (ancestorsRootppmpmpmpp_sound S hp) seedsRootppmpmpmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 12) :=
    S.run_area hsigns hbase areaRootppmpmpmppSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 24) :=
    S.run_area hsigns h0 areaRootppmpmpmppSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 36) :=
    S.run_area hsigns h1 areaRootppmpmpmppSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 48) :=
    S.run_area hsigns h2 areaRootppmpmpmppSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 60) :=
    S.run_area hsigns h3 areaRootppmpmpmppSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 72) :=
    S.run_area hsigns h4 areaRootppmpmpmppSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 84) :=
    S.run_area hsigns h5 areaRootppmpmpmppSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 96) :=
    S.run_area hsigns h6 areaRootppmpmpmppSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 108) :=
    S.run_area hsigns h7 areaRootppmpmpmppSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 120) :=
    S.run_area hsigns h8 areaRootppmpmpmppSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 132) :=
    S.run_area hsigns h9 areaRootppmpmpmppSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 144) :=
    S.run_area hsigns h10 areaRootppmpmpmppSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 156) :=
    S.run_area hsigns h11 areaRootppmpmpmppSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 168) :=
    S.run_area hsigns h12 areaRootppmpmpmppSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 180) :=
    S.run_area hsigns h13 areaRootppmpmpmppSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 192) :=
    S.run_area hsigns h14 areaRootppmpmpmppSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 204) :=
    S.run_area hsigns h15 areaRootppmpmpmppSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 216) :=
    S.run_area hsigns h16 areaRootppmpmpmppSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 228) :=
    S.run_area hsigns h17 areaRootppmpmpmppSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 240) :=
    S.run_area hsigns h18 areaRootppmpmpmppSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 252) :=
    S.run_area hsigns h19 areaRootppmpmpmppSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 264) :=
    S.run_area hsigns h20 areaRootppmpmpmppSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 276) :=
    S.run_area hsigns h21 areaRootppmpmpmppSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 288) :=
    S.run_area hsigns h22 areaRootppmpmpmppSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 300) :=
    S.run_area hsigns h23 areaRootppmpmpmppSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 312) :=
    S.run_area hsigns h24 areaRootppmpmpmppSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 324) :=
    S.run_area hsigns h25 areaRootppmpmpmppSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 336) :=
    S.run_area hsigns h26 areaRootppmpmpmppSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 348) :=
    S.run_area hsigns h27 areaRootppmpmpmppSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 360) :=
    S.run_area hsigns h28 areaRootppmpmpmppSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 372) :=
    S.run_area hsigns h29 areaRootppmpmpmppSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 384) :=
    S.run_area hsigns h30 areaRootppmpmpmppSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 396) :=
    S.run_area hsigns h31 areaRootppmpmpmppSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 408) :=
    S.run_area hsigns h32 areaRootppmpmpmppSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 420) :=
    S.run_area hsigns h33 areaRootppmpmpmppSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 432) :=
    S.run_area hsigns h34 areaRootppmpmpmppSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 444) :=
    S.run_area hsigns h35 areaRootppmpmpmppSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 456) :=
    S.run_area hsigns h36 areaRootppmpmpmppSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 468) :=
    S.run_area hsigns h37 areaRootppmpmpmppSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 480) :=
    S.run_area hsigns h38 areaRootppmpmpmppSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 492) :=
    S.run_area hsigns h39 areaRootppmpmpmppSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 504) :=
    S.run_area hsigns h40 areaRootppmpmpmppSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 516) :=
    S.run_area hsigns h41 areaRootppmpmpmppSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 528) :=
    S.run_area hsigns h42 areaRootppmpmpmppSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 540) :=
    S.run_area hsigns h43 areaRootppmpmpmppSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 552) :=
    S.run_area hsigns h44 areaRootppmpmpmppSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 564) :=
    S.run_area hsigns h45 areaRootppmpmpmppSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 576) :=
    S.run_area hsigns h46 areaRootppmpmpmppSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 588) :=
    S.run_area hsigns h47 areaRootppmpmpmppSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 600) :=
    S.run_area hsigns h48 areaRootppmpmpmppSlice49
  have h50 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 612) :=
    S.run_area hsigns h49 areaRootppmpmpmppSlice50
  have h51 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 624) :=
    S.run_area hsigns h50 areaRootppmpmpmppSlice51
  have h52 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 636) :=
    S.run_area hsigns h51 areaRootppmpmpmppSlice52
  have h53 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 648) :=
    S.run_area hsigns h52 areaRootppmpmpmppSlice53
  have h54 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 660) :=
    S.run_area hsigns h53 areaRootppmpmpmppSlice54
  have h55 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 672) :=
    S.run_area hsigns h54 areaRootppmpmpmppSlice55
  have h56 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 684) :=
    S.run_area hsigns h55 areaRootppmpmpmppSlice56
  have h57 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 696) :=
    S.run_area hsigns h56 areaRootppmpmpmppSlice57
  have h58 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 708) :=
    S.run_area hsigns h57 areaRootppmpmpmppSlice58
  have h59 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 720) :=
    S.run_area hsigns h58 areaRootppmpmpmppSlice59
  have h60 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 732) :=
    S.run_area hsigns h59 areaRootppmpmpmppSlice60
  have h61 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 744) :=
    S.run_area hsigns h60 areaRootppmpmpmppSlice61
  have h62 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 756) :=
    S.run_area hsigns h61 areaRootppmpmpmppSlice62
  have h63 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 768) :=
    S.run_area hsigns h62 areaRootppmpmpmppSlice63
  have h64 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 780) :=
    S.run_area hsigns h63 areaRootppmpmpmppSlice64
  have h65 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 792) :=
    S.run_area hsigns h64 areaRootppmpmpmppSlice65
  have h66 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 804) :=
    S.run_area hsigns h65 areaRootppmpmpmppSlice66
  have h67 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 816) :=
    S.run_area hsigns h66 areaRootppmpmpmppSlice67
  have h68 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 828) :=
    S.run_area hsigns h67 areaRootppmpmpmppSlice68
  have h69 : RecordsHold A (recordsThrough seedsRootppmpmpmpp stepsRootppmpmpmpp 840) :=
    S.run_area hsigns h68 areaRootppmpmpmppSlice69
  exact h69

def endRootppmpmpmpp : ScalarEnd := .interval 916 919

theorem terminalRootppmpmpmpp_checked : endRootppmpmpmpp.check tableRootppmpmpmpp recordsRootppmpmpmpp = true := by decide +kernel

theorem caseRootppmpmpmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpmpmpp) : False :=
  S.scalar_end (signsRootppmpmpmpp_sound S hp) (recordsRootppmpmpmpp_sound S hp) terminalRootppmpmpmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
