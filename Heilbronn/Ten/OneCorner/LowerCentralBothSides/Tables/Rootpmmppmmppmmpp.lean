module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks2
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks3
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks4
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks5
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks6
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks7
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks8
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks9
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks10
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks11
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks12
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks13
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks14
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks15
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks16
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks17
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks18
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmpp.Checks19

/-! Exact signed and affine deductions for rootpmmppmmppmmpp. -/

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

theorem recordsRootpmmppmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpp) : RecordsHold A recordsRootpmmppmmppmmpp := by
  have hsigns := signsRootpmmppmmppmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmppmmpp_sound S hp) (ancestorsRootpmmppmmppmmpp_sound S hp) seedsRootpmmppmmppmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 12) :=
    S.run_area hsigns hbase areaRootpmmppmmppmmppSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 24) :=
    S.run_area hsigns h0 areaRootpmmppmmppmmppSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 36) :=
    S.run_area hsigns h1 areaRootpmmppmmppmmppSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 48) :=
    S.run_area hsigns h2 areaRootpmmppmmppmmppSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 60) :=
    S.run_area hsigns h3 areaRootpmmppmmppmmppSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 72) :=
    S.run_area hsigns h4 areaRootpmmppmmppmmppSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 84) :=
    S.run_area hsigns h5 areaRootpmmppmmppmmppSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 96) :=
    S.run_area hsigns h6 areaRootpmmppmmppmmppSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 108) :=
    S.run_area hsigns h7 areaRootpmmppmmppmmppSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 120) :=
    S.run_area hsigns h8 areaRootpmmppmmppmmppSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 132) :=
    S.run_area hsigns h9 areaRootpmmppmmppmmppSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 144) :=
    S.run_area hsigns h10 areaRootpmmppmmppmmppSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 156) :=
    S.run_area hsigns h11 areaRootpmmppmmppmmppSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 168) :=
    S.run_area hsigns h12 areaRootpmmppmmppmmppSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 180) :=
    S.run_area hsigns h13 areaRootpmmppmmppmmppSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 192) :=
    S.run_area hsigns h14 areaRootpmmppmmppmmppSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 204) :=
    S.run_area hsigns h15 areaRootpmmppmmppmmppSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 216) :=
    S.run_area hsigns h16 areaRootpmmppmmppmmppSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 228) :=
    S.run_area hsigns h17 areaRootpmmppmmppmmppSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 240) :=
    S.run_area hsigns h18 areaRootpmmppmmppmmppSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 252) :=
    S.run_area hsigns h19 areaRootpmmppmmppmmppSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 264) :=
    S.run_area hsigns h20 areaRootpmmppmmppmmppSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 276) :=
    S.run_area hsigns h21 areaRootpmmppmmppmmppSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 288) :=
    S.run_area hsigns h22 areaRootpmmppmmppmmppSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 300) :=
    S.run_area hsigns h23 areaRootpmmppmmppmmppSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 312) :=
    S.run_area hsigns h24 areaRootpmmppmmppmmppSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 324) :=
    S.run_area hsigns h25 areaRootpmmppmmppmmppSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 336) :=
    S.run_area hsigns h26 areaRootpmmppmmppmmppSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 348) :=
    S.run_area hsigns h27 areaRootpmmppmmppmmppSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 360) :=
    S.run_area hsigns h28 areaRootpmmppmmppmmppSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 372) :=
    S.run_area hsigns h29 areaRootpmmppmmppmmppSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 384) :=
    S.run_area hsigns h30 areaRootpmmppmmppmmppSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 396) :=
    S.run_area hsigns h31 areaRootpmmppmmppmmppSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 408) :=
    S.run_area hsigns h32 areaRootpmmppmmppmmppSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 420) :=
    S.run_area hsigns h33 areaRootpmmppmmppmmppSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 432) :=
    S.run_area hsigns h34 areaRootpmmppmmppmmppSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 444) :=
    S.run_area hsigns h35 areaRootpmmppmmppmmppSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 456) :=
    S.run_area hsigns h36 areaRootpmmppmmppmmppSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 468) :=
    S.run_area hsigns h37 areaRootpmmppmmppmmppSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 480) :=
    S.run_area hsigns h38 areaRootpmmppmmppmmppSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 492) :=
    S.run_area hsigns h39 areaRootpmmppmmppmmppSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 504) :=
    S.run_area hsigns h40 areaRootpmmppmmppmmppSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 516) :=
    S.run_area hsigns h41 areaRootpmmppmmppmmppSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 528) :=
    S.run_area hsigns h42 areaRootpmmppmmppmmppSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 540) :=
    S.run_area hsigns h43 areaRootpmmppmmppmmppSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 552) :=
    S.run_area hsigns h44 areaRootpmmppmmppmmppSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 564) :=
    S.run_area hsigns h45 areaRootpmmppmmppmmppSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 576) :=
    S.run_area hsigns h46 areaRootpmmppmmppmmppSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 588) :=
    S.run_area hsigns h47 areaRootpmmppmmppmmppSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 600) :=
    S.run_area hsigns h48 areaRootpmmppmmppmmppSlice49
  have h50 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 612) :=
    S.run_area hsigns h49 areaRootpmmppmmppmmppSlice50
  have h51 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 624) :=
    S.run_area hsigns h50 areaRootpmmppmmppmmppSlice51
  have h52 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 636) :=
    S.run_area hsigns h51 areaRootpmmppmmppmmppSlice52
  have h53 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 648) :=
    S.run_area hsigns h52 areaRootpmmppmmppmmppSlice53
  have h54 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 660) :=
    S.run_area hsigns h53 areaRootpmmppmmppmmppSlice54
  have h55 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 672) :=
    S.run_area hsigns h54 areaRootpmmppmmppmmppSlice55
  have h56 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 684) :=
    S.run_area hsigns h55 areaRootpmmppmmppmmppSlice56
  have h57 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 696) :=
    S.run_area hsigns h56 areaRootpmmppmmppmmppSlice57
  have h58 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 708) :=
    S.run_area hsigns h57 areaRootpmmppmmppmmppSlice58
  have h59 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 720) :=
    S.run_area hsigns h58 areaRootpmmppmmppmmppSlice59
  have h60 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 732) :=
    S.run_area hsigns h59 areaRootpmmppmmppmmppSlice60
  have h61 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 744) :=
    S.run_area hsigns h60 areaRootpmmppmmppmmppSlice61
  have h62 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 756) :=
    S.run_area hsigns h61 areaRootpmmppmmppmmppSlice62
  have h63 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 768) :=
    S.run_area hsigns h62 areaRootpmmppmmppmmppSlice63
  have h64 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 780) :=
    S.run_area hsigns h63 areaRootpmmppmmppmmppSlice64
  have h65 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 792) :=
    S.run_area hsigns h64 areaRootpmmppmmppmmppSlice65
  have h66 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 804) :=
    S.run_area hsigns h65 areaRootpmmppmmppmmppSlice66
  have h67 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 816) :=
    S.run_area hsigns h66 areaRootpmmppmmppmmppSlice67
  have h68 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 828) :=
    S.run_area hsigns h67 areaRootpmmppmmppmmppSlice68
  have h69 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 840) :=
    S.run_area hsigns h68 areaRootpmmppmmppmmppSlice69
  have h70 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 852) :=
    S.run_area hsigns h69 areaRootpmmppmmppmmppSlice70
  have h71 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 864) :=
    S.run_area hsigns h70 areaRootpmmppmmppmmppSlice71
  have h72 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 876) :=
    S.run_area hsigns h71 areaRootpmmppmmppmmppSlice72
  have h73 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpp stepsRootpmmppmmppmmpp 885) :=
    S.run_area hsigns h72 areaRootpmmppmmppmmppSlice73
  exact h73

def factorsRootpmmppmmppmmpp : List PhysicalFactor := [
   ⟨.quadArea (3,1,2,8) false (.original (.scalar 936)) [6,7] 18 75 37 23,[((-32271/500000),[]),((1381/125000),[0]),((-1381/125000),[0,10]),((-170323/200000),[1,2]),((170323/200000),[1,11]),((862663/1000000),[2,10]),((-862663/1000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),5,0,3,false⟩,52,664,917,7,0,0,922⟩,[((-93/1000),[0]),((-10997/12500),[2,4]),((10997/12500),[5])]⟩,
   ⟨.barycentric ⟨⟨(0,4,1),7,0,4,false⟩,103,946,914,13,0,0,923⟩,[((-93/1000),[0,3]),((1893/3125),[3,9]),((-1893/3125),[8])]⟩,
   ⟨.barycentric ⟨⟨(0,8,1),7,4,9,false⟩,53,34,914,929,913,48,29⟩,[((-7770801/500000000),[]),((41017/100000),[0,3]),((-41017/100000),[0,12]),((-10997/12500),[3,9]),((52369/250000),[3,11]),((83557/500000),[3,13]),((10997/12500),[8]),((-10997/12500),[8,13]),((10997/12500),[9,12]),((-52369/250000),[10]),((52369/250000),[10,13]),((-52369/250000),[11,12]),((-83557/500000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,2,3,false⟩,101,36,8,947,909,0,0⟩,[((12819/25000),[1,2]),((-1893/3125),[1,7]),((-1893/3125),[2,6]),((1893/3125),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,936,36,930,548,935,0,909⟩,[((-93/1000),[0,1]),((-19413/125000),[1,2]),((862663/1000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,2,3,false⟩,936,36,930,548,18,0,0⟩,[((-93/1000),[0]),((93/1000),[0,1]),((769663/1000000),[1,2]),((-862663/1000000),[1,7]),((-862663/1000000),[2,6]),((862663/1000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,1,true⟩,936,933,490,541,0,935,922⟩,[((-19413/125000),[0]),((-117613/1000000),[0,1]),((862663/1000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,8),6,3,8,true⟩,57,42,932,548,75,37,0⟩,[((-93/1000),[0]),((93/1000),[0,10]),((46419/125000),[1,2]),((-46419/125000),[1,11]),((-4730537757/6250000000),[2,6]),((1828337757/6250000000),[2,10]),((4730537757/6250000000),[6,11]),((4730537757/6250000000),[7]),((-4730537757/6250000000),[7,10]),((-1828337757/6250000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(1,2,8),7,0,1,true⟩,57,934,34,541,0,935,926⟩,[((-93/1000),[0,1]),((4730537757/6250000000),[0,8]),((-19413/125000),[0,10])]⟩,
   ⟨.barycentric ⟨⟨(1,6,3),7,1,6,false⟩,942,918,490,32,0,0,930⟩,[((-93/1000),[0]),((-521359/1000000),[0,6]),((614359/1000000),[0,8]),((-93/1000),[2,6]),((614359/1000000),[6,9]),((93/1000),[7]),((-614359/1000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(1,6,8),7,0,1,true⟩,557,915,34,32,0,924,926⟩,[((-93/1000),[0,6]),((508583/1000000),[0,8]),((-93/1000),[0,10])]⟩,
   ⟨.endpoint (1,2,4) true 937,[((188447/250000),[]),(1,[0,1]),((-1),[0,3]),((-1),[1])]⟩,
   ⟨.endpoint (0,2,4) true 927,[((3423/4000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,2,5) true 553,[((136601/500000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,1,4) false 103,[((1893/3125),[]),((-1),[0,3])]⟩,
   ⟨.endpoint (0,1,7) false 939,[((37659/100000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 925,[((45639/125000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 37,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 43,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 544,[((-31753/250000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,8) false 40,[((-279/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (3,4,8) true 44,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,8) true 866,[((-58727/500000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,8) true 46,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 941,[((-23323/200000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 18,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,8) true 23,[((-347/500),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 559,[((-42663/125000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 20,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,8) false 75,[((-31523/200000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,9) true 911,[((-29561/200000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) false 930,[((-434243/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 29,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 34,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,5,8) true 638,[((-198563/500000),[]),((-1),[0,4]),(1,[0,10]),(1,[4,11]),((-1),[5,10])]⟩,
   ⟨.endpoint (1,6,8) true 932,[((-46419/125000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (1,6,9) true 33,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,7) true 582,[((-344289/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 921,[((-22069/100000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 566,[((-124277/1000000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,7) true 583,[((-186887/500000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 7,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,4,5) false 11,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,1,2) false 935,[((-406451/1000000),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,4) false 923,[((-406451/1000000),[]),(1,[0,3])]⟩,
   ⟨.endpoint (0,1,7) false 914,[((-52369/250000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,8) false 926,[((-142529/200000),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,5) false 917,[((-92759/500000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 924,[((-6694/15625),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,7,8) false 929,[((-41017/100000),[]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,5,2,8) [6,7] false) true,[((-93/125),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.quadSupport (3,1,2,8) false (.original (.scalar 936)) [6,7] (.opposite [] [6,7] (139/10)),[((-430037/1000000),[0]),((430037/1000000),[0,10]),((-12927/10000),[1,2]),((12927/10000),[1,11]),((862663/1000000),[2,10]),((-862663/1000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,2,6,7) [5] true (.opposite [5] [] (149/20)),(0,2,7),(0,2,6),(0,6,7),true,true,true,(13857/20000),537,947⟩,[((-26010380111/500000000000),[]),((246607/500000),[1,7]),((-587377/1000000),[1,9]),((13857/20000),[6,9]),((-13857/20000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,2,6,7) [5] true (.opposite [5] [] (149/20)),(0,2,7),(0,2,6),(0,6,7),true,true,true,(13857/20000),582,943⟩,[((-2327737929/25000000000),[]),((344289/1000000),[1,7]),((-42241/100000),[1,9]),((13857/20000),[6,9]),((-13857/20000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,7,0) [5] true (.opposite [5] [] (149/20)),(0,3,4),(3,4,7),(0,3,7),true,true,true,(13857/20000),928,940⟩,[((19069844323/250000000000),[]),((-185981/1000000),[2,3]),((35329/1000000),[2,8]),((728179/1000000),[3,9]),((-728179/1000000),[8]),((-35329/1000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,8,3) [6,7] true (.standard 2),(1,2,3),(1,2,8),(1,3,8),true,true,false,(897/1000),936,23⟩,[((-299344061/500000000),[]),((347/500),[0]),((-659663/1000000),[0,1]),((-34337/1000000),[0,10]),((-203/1000),[1,2]),((862663/1000000),[1,11]),((897/1000),[2,10]),((-897/1000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,1,2,8) [6,7] true (.opposite [] [6,7] (139/10)),(1,3,8),(1,2,3),(2,3,8),false,true,false,(12927/10000),75,936⟩,[((-27193725749/200000000000),[]),((-136211/500000),[0]),((-31523/200000),[0,1]),((430037/1000000),[0,10]),((-227017/200000),[1,2]),((12927/10000),[1,11]),((862663/1000000),[2,10]),((-862663/1000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (8,1,5,2) [6,7] true (.standard 1),(1,2,8),(1,5,8),(2,5,8),true,true,false,(53103/62500),57,638⟩,[((-939309768643191/3125000000000000),[]),((226261/500000),[0,1]),((-4730537757/6250000000),[0,4]),((1902275257/6250000000),[0,10]),((-53103/62500),[1,5]),((198563/500000),[1,11]),((-579762243/6250000000),[4,11]),((579762243/6250000000),[5,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (8,1,5,2) [6,7] true (.standard 1),(1,2,8),(1,5,8),(2,5,8),true,true,false,(53103/62500),23,938⟩,[((-98549041/250000000),[]),((140821/500000),[0,1]),((-347/500),[0,4]),((206179/500000),[0,10]),((-53103/62500),[1,5]),((284003/500000),[1,11]),((-2432/15625),[4,11]),((2432/15625),[5,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),58,548⟩,[((-12725087097375297/125000000000000000),[]),((-117947076669/1000000000000),[0,1]),((-37356923331/1000000000000),[0,6]),((19413/125000),[0,12]),((655493076669/1000000000000),[1,7]),((-268773/500000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),559,944⟩,[((-2496084141/25000000000),[]),((59011/1000000),[0,1]),((-175773/500000),[0,6]),((58507/200000),[0,12]),((42663/125000),[1,7]),((-80063/200000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,2,6) [7] true (.standard 0),(1,6,9),(1,2,9),(2,6,9),true,true,true,(2697/5000),33,58⟩,[((-182882568390651/1000000000000000),[]),((-279/1000),[0,1]),((-116093076669/1000000000000),[0,6]),((395093076669/1000000000000),[0,12]),((2697/5000),[1,7]),((-651/2500),[1,13]),((655493076669/1000000000000),[6,13]),((-655493076669/1000000000000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (3,4,9,7,2) true,(2,3,4),(2,3,7),(3,4,7),true,true,true,(1023/1000),901,933⟩,[((30599361/160000000),[]),((61337/100000),[1]),((-16049/200000),[1,2]),((-853/1600),[1,9]),((-40963/100000),[2,3]),((3919/8000),[2,8]),((1023/1000),[3,9]),((-1023/1000),[8]),((-3919/8000),[9])]⟩]

def polynomialsRootpmmppmmppmmpp : List Polynomial := factorsRootpmmppmmppmmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpp) : ∀ p ∈ polynomialsRootpmmppmmppmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmppmmpp_sound S hp) (signsRootpmmppmmppmmpp_sound S hp) (recordsRootpmmppmmppmmpp_sound S hp)
  decide +kernel

def midRootpmmppmmppmmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((172769/1000000),(601023/1000000)),((172769/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(289857/500000)),((3022/15625),(18793/31250)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmppmmpp : Box := [((152603/200000),(13028/15625)),((622943/1000000),(13149/20000)),((146337/200000),(13028/15625)),((622943/1000000),(13149/20000)),((119863/500000),(353411/1000000)),((128031/500000),(23993/62500)),((292383/500000),(709063/1000000)),((213981/1000000),(349319/1000000)),((35887/125000),(186827/500000)),((549577/1000000),(21409/31250)),((492631/500000),1),((477683/1000000),(117429/200000)),((115257/500000),(198811/500000)),((474937/500000),1)]

def cutsRootpmmppmmppmmpp : List Cut := [
   ⟨40,11,true,(3921/15625)⟩,
   ⟨13,1,false,(3423/4000)⟩,
   ⟨45,1,true,(231001/500000)⟩,
   ⟨48,0,true,(142529/200000)⟩,
   ⟨48,10,true,(202511/250000)⟩,
   ⟨46,3,true,(231001/500000)⟩,
   ⟨15,3,false,(850017/1000000)⟩,
   ⟨19,1,false,(852103/1000000)⟩,
   ⟨28,0,true,(152603/200000)⟩,
   ⟨28,1,false,(69801/100000)⟩,
   ⟨28,10,true,(928607/1000000)⟩,
   ⟨28,11,true,(477683/1000000)⟩,
   ⟨27,2,true,(477683/1000000)⟩,
   ⟨12,3,false,(422207/500000)⟩,
   ⟨29,12,true,(115257/500000)⟩,
   ⟨23,2,true,(597077/1000000)⟩,
   ⟨23,3,false,(790051/1000000)⟩,
   ⟨31,2,true,(616503/1000000)⟩,
   ⟨32,13,true,(844089/1000000)⟩,
   ⟨34,0,false,(13028/15625)⟩,
   ⟨34,3,true,(622943/1000000)⟩,
   ⟨34,12,false,(198811/500000)⟩,
   ⟨34,13,true,(474937/500000)⟩,
   ⟨41,5,true,(44511/250000)⟩,
   ⟨14,5,false,(36959/62500)⟩,
   ⟨22,4,false,(67993/125000)⟩,
   ⟨24,2,true,(619667/1000000)⟩,
   ⟨49,4,true,(222499/1000000)⟩,
   ⟨17,4,false,(478513/1000000)⟩,
   ⟨30,4,false,(218711/500000)⟩,
   ⟨30,5,false,(17391/40000)⟩,
   ⟨25,2,true,(640621/1000000)⟩,
   ⟨25,6,false,(768701/1000000)⟩,
   ⟨38,7,false,(259747/500000)⟩,
   ⟨50,6,true,(64227/125000)⟩,
   ⟨39,9,true,(493243/1000000)⟩,
   ⟨26,9,false,(791587/1000000)⟩,
   ⟨47,8,true,(7851/31250)⟩,
   ⟨16,8,false,(123389/250000)⟩,
   ⟨20,8,false,(228423/500000)⟩,
   ⟨33,7,false,(108721/250000)⟩,
   ⟨43,5,true,(235537/1000000)⟩,
   ⟨44,4,true,(119863/500000)⟩,
   ⟨35,9,false,(685481/1000000)⟩,
   ⟨51,9,true,(530179/1000000)⟩,
   ⟨36,5,false,(23993/62500)⟩,
   ⟨42,9,true,(267359/500000)⟩,
   ⟨21,4,false,(13433/31250)⟩,
   ⟨37,7,false,(349319/1000000)⟩,
   ⟨53,2,false,(13028/15625)⟩,
   ⟨52,1,true,(622943/1000000)⟩,
   ⟨52,3,false,(69801/100000)⟩,
   ⟨56,6,true,(53969/100000)⟩,
   ⟨57,6,true,(546117/1000000)⟩,
   ⟨58,8,false,(22487/50000)⟩,
   ⟨55,1,false,(133467/200000)⟩,
   ⟨55,10,true,(980489/1000000)⟩,
   ⟨0,2,true,(134399/200000)⟩,
   ⟨59,2,true,(146151/200000)⟩,
   ⟨60,1,false,(13149/20000)⟩,
   ⟨60,2,true,(146337/200000)⟩,
   ⟨60,10,true,(492631/500000)⟩,
   ⟨54,4,false,(202911/500000)⟩,
   ⟨61,4,false,(365913/1000000)⟩,
   ⟨62,4,false,(353411/1000000)⟩,
   ⟨63,6,true,(569821/1000000)⟩,
   ⟨64,6,true,(575293/1000000)⟩,
   ⟨65,6,true,(292383/500000)⟩,
   ⟨66,8,false,(52507/125000)⟩,
   ⟨18,3,false,(13149/20000)⟩,
   ⟨1,5,true,(128031/500000)⟩,
   ⟨2,8,false,(186827/500000)⟩,
   ⟨3,9,false,(21409/31250)⟩,
   ⟨4,6,false,(360027/500000)⟩,
   ⟨5,7,true,(213981/1000000)⟩,
   ⟨6,6,false,(711603/1000000)⟩,
   ⟨7,8,true,(132479/500000)⟩,
   ⟨8,6,false,(709063/1000000)⟩,
   ⟨9,8,true,(139353/500000)⟩,
   ⟨10,9,true,(549577/1000000)⟩,
   ⟨11,8,true,(35887/125000)⟩,
   ⟨19,11,false,(117429/200000)⟩]

theorem midRootpmmppmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpp) : midRootpmmppmmppmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmppmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmppmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpp) : boxRootpmmppmmppmmpp.Holds x := by
  have hb := midRootpmmppmmppmmpp_sound S hp
  have hf := factorsRootpmmppmmppmmpp_sound S hp
  have b0 : Box.Holds [((152603/200000),(13028/15625)),((231001/500000),(69801/100000)),((640621/1000000),(879759/1000000)),((622943/1000000),(790051/1000000)),((222499/1000000),(218711/500000)),((44511/250000),(17391/40000)),((26827/62500),(171459/200000)),((37733/200000),(289857/500000)),((3022/15625),(18793/31250)),((397647/1000000),(86261/100000)),((928607/1000000),1),((477683/1000000),(9588/15625)),((115257/500000),(198811/500000)),((474937/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmppmmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((152603/200000),(13028/15625)),((622943/1000000),(13149/20000)),((146337/200000),(13028/15625)),((622943/1000000),(69801/100000)),((119863/500000),(365913/1000000)),((235537/1000000),(23993/62500)),((546117/1000000),(768701/1000000)),((37733/200000),(349319/1000000)),((7851/31250),(22487/50000)),((267359/500000),(685481/1000000)),((492631/500000),1),((477683/1000000),(9588/15625)),((115257/500000),(198811/500000)),((474937/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmmppmmpp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((152603/200000),(13028/15625)),((622943/1000000),(13149/20000)),((146337/200000),(13028/15625)),((622943/1000000),(13149/20000)),((119863/500000),(353411/1000000)),((128031/500000),(23993/62500)),((292383/500000),(709063/1000000)),((213981/1000000),(349319/1000000)),((35887/125000),(186827/500000)),((549577/1000000),(21409/31250)),((492631/500000),1),((477683/1000000),(117429/200000)),((115257/500000),(198811/500000)),((474937/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmppmmppmmpp.drop 64).take 18) (by decide +kernel)
  exact b2

theorem terminalRootpmmppmmppmmpp_checked : emptyBox polynomialsRootpmmppmmppmmpp[28]! boxRootpmmppmmppmmpp = true := by decide +kernel

theorem caseRootpmmppmmppmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpp) : False :=
  by
  apply emptyBox_sound terminalRootpmmppmmppmmpp_checked (boxRootpmmppmmppmmpp_sound S hp)
  apply factorsRootpmmppmmppmmpp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmppmmppmmpp) (n := 28) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
