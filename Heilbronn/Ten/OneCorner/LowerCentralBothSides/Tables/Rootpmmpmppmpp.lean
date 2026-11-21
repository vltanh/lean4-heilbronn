module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks2
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks3
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks4
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks5
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks6
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks7
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks8
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks9
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks10
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks11
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks12
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks13
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks14
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks15
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks16
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks17
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmpp.Checks18

/-! Exact signed and affine deductions for rootpmmpmppmpp. -/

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

theorem recordsRootpmmpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpp) : RecordsHold A recordsRootpmmpmppmpp := by
  have hsigns := signsRootpmmpmppmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmppmpp_sound S hp) (ancestorsRootpmmpmppmpp_sound S hp) seedsRootpmmpmppmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 12) :=
    S.run_area hsigns hbase areaRootpmmpmppmppSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 24) :=
    S.run_area hsigns h0 areaRootpmmpmppmppSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 36) :=
    S.run_area hsigns h1 areaRootpmmpmppmppSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 48) :=
    S.run_area hsigns h2 areaRootpmmpmppmppSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 60) :=
    S.run_area hsigns h3 areaRootpmmpmppmppSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 72) :=
    S.run_area hsigns h4 areaRootpmmpmppmppSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 84) :=
    S.run_area hsigns h5 areaRootpmmpmppmppSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 96) :=
    S.run_area hsigns h6 areaRootpmmpmppmppSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 108) :=
    S.run_area hsigns h7 areaRootpmmpmppmppSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 120) :=
    S.run_area hsigns h8 areaRootpmmpmppmppSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 132) :=
    S.run_area hsigns h9 areaRootpmmpmppmppSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 144) :=
    S.run_area hsigns h10 areaRootpmmpmppmppSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 156) :=
    S.run_area hsigns h11 areaRootpmmpmppmppSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 168) :=
    S.run_area hsigns h12 areaRootpmmpmppmppSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 180) :=
    S.run_area hsigns h13 areaRootpmmpmppmppSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 192) :=
    S.run_area hsigns h14 areaRootpmmpmppmppSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 204) :=
    S.run_area hsigns h15 areaRootpmmpmppmppSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 216) :=
    S.run_area hsigns h16 areaRootpmmpmppmppSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 228) :=
    S.run_area hsigns h17 areaRootpmmpmppmppSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 240) :=
    S.run_area hsigns h18 areaRootpmmpmppmppSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 252) :=
    S.run_area hsigns h19 areaRootpmmpmppmppSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 264) :=
    S.run_area hsigns h20 areaRootpmmpmppmppSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 276) :=
    S.run_area hsigns h21 areaRootpmmpmppmppSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 288) :=
    S.run_area hsigns h22 areaRootpmmpmppmppSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 300) :=
    S.run_area hsigns h23 areaRootpmmpmppmppSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 312) :=
    S.run_area hsigns h24 areaRootpmmpmppmppSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 324) :=
    S.run_area hsigns h25 areaRootpmmpmppmppSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 336) :=
    S.run_area hsigns h26 areaRootpmmpmppmppSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 348) :=
    S.run_area hsigns h27 areaRootpmmpmppmppSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 360) :=
    S.run_area hsigns h28 areaRootpmmpmppmppSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 372) :=
    S.run_area hsigns h29 areaRootpmmpmppmppSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 384) :=
    S.run_area hsigns h30 areaRootpmmpmppmppSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 396) :=
    S.run_area hsigns h31 areaRootpmmpmppmppSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 408) :=
    S.run_area hsigns h32 areaRootpmmpmppmppSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 420) :=
    S.run_area hsigns h33 areaRootpmmpmppmppSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 432) :=
    S.run_area hsigns h34 areaRootpmmpmppmppSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 444) :=
    S.run_area hsigns h35 areaRootpmmpmppmppSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 456) :=
    S.run_area hsigns h36 areaRootpmmpmppmppSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 468) :=
    S.run_area hsigns h37 areaRootpmmpmppmppSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 480) :=
    S.run_area hsigns h38 areaRootpmmpmppmppSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 492) :=
    S.run_area hsigns h39 areaRootpmmpmppmppSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 504) :=
    S.run_area hsigns h40 areaRootpmmpmppmppSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 516) :=
    S.run_area hsigns h41 areaRootpmmpmppmppSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 528) :=
    S.run_area hsigns h42 areaRootpmmpmppmppSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 540) :=
    S.run_area hsigns h43 areaRootpmmpmppmppSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 552) :=
    S.run_area hsigns h44 areaRootpmmpmppmppSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 564) :=
    S.run_area hsigns h45 areaRootpmmpmppmppSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 576) :=
    S.run_area hsigns h46 areaRootpmmpmppmppSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 588) :=
    S.run_area hsigns h47 areaRootpmmpmppmppSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 600) :=
    S.run_area hsigns h48 areaRootpmmpmppmppSlice49
  have h50 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 612) :=
    S.run_area hsigns h49 areaRootpmmpmppmppSlice50
  have h51 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 624) :=
    S.run_area hsigns h50 areaRootpmmpmppmppSlice51
  have h52 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 636) :=
    S.run_area hsigns h51 areaRootpmmpmppmppSlice52
  have h53 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 648) :=
    S.run_area hsigns h52 areaRootpmmpmppmppSlice53
  have h54 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 660) :=
    S.run_area hsigns h53 areaRootpmmpmppmppSlice54
  have h55 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 672) :=
    S.run_area hsigns h54 areaRootpmmpmppmppSlice55
  have h56 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 684) :=
    S.run_area hsigns h55 areaRootpmmpmppmppSlice56
  have h57 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 696) :=
    S.run_area hsigns h56 areaRootpmmpmppmppSlice57
  have h58 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 708) :=
    S.run_area hsigns h57 areaRootpmmpmppmppSlice58
  have h59 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 720) :=
    S.run_area hsigns h58 areaRootpmmpmppmppSlice59
  have h60 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 732) :=
    S.run_area hsigns h59 areaRootpmmpmppmppSlice60
  have h61 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 744) :=
    S.run_area hsigns h60 areaRootpmmpmppmppSlice61
  have h62 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 756) :=
    S.run_area hsigns h61 areaRootpmmpmppmppSlice62
  have h63 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 768) :=
    S.run_area hsigns h62 areaRootpmmpmppmppSlice63
  have h64 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 780) :=
    S.run_area hsigns h63 areaRootpmmpmppmppSlice64
  have h65 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 792) :=
    S.run_area hsigns h64 areaRootpmmpmppmppSlice65
  have h66 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 804) :=
    S.run_area hsigns h65 areaRootpmmpmppmppSlice66
  have h67 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 816) :=
    S.run_area hsigns h66 areaRootpmmpmppmppSlice67
  have h68 : RecordsHold A (recordsThrough seedsRootpmmpmppmpp stepsRootpmmpmppmpp 822) :=
    S.run_area hsigns h67 areaRootpmmpmppmppSlice68
  exact h68

def factorsRootpmmpmppmpp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,4),6,2,4,false⟩,58,33,17,877,8,0,0⟩,[((786439/1000000),[1]),((-879439/1000000),[1,7]),((879439/1000000),[3,7]),((-879439/1000000),[6])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),5,0,1,false⟩,61,887,891,9,0,52,56⟩,[((132330902115489/1250000000000000),[]),((214999/1000000),[0,1]),((-879439/1000000),[0,4]),((93/1000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),5,2,3,false⟩,61,887,891,9,876,0,885⟩,[((351829/1000000),[1,2]),((-879439/1000000),[1,5]),((93/1000),[1,13]),((-879439/1000000),[2,4]),((93/1000),[2,12]),((879439/1000000),[5]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),5,2,4,false⟩,61,887,891,9,8,0,886⟩,[((351829/1000000),[1]),((-879439/1000000),[1,5]),((93/1000),[1,13]),((879439/1000000),[3,5]),((-93/1000),[3,13]),((-879439/1000000),[4]),((93/1000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,0,1,false⟩,61,38,903,900,0,52,56⟩,[((537070232199039/6250000000000000),[]),((163807/1000000),[0,1]),((-879439/1000000),[0,8]),((255783/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,0,2,true⟩,61,38,903,900,0,0,61⟩,[((48837885987/500000000000),[]),((-879439/1000000),[1,9]),((255783/500000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,1,5,true⟩,61,38,903,900,3,892,73⟩,[((6334482711/125000000000),[]),((163807/1000000),[0,1]),((55533/500000),[0,4]),((-879439/1000000),[0,8]),((255783/500000),[0,12]),((-163807/1000000),[1,5]),((-879439/1000000),[4,9]),((255783/500000),[4,13]),((879439/1000000),[5,8]),((-255783/500000),[5,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,2,4,false⟩,61,38,903,900,8,0,886⟩,[((274873/1000000),[1]),((-879439/1000000),[1,9]),((255783/500000),[1,13]),((879439/1000000),[3,9]),((-255783/500000),[3,13]),((-879439/1000000),[8]),((255783/500000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,2,6,false⟩,61,38,903,900,877,0,37⟩,[((274873/1000000),[1,7]),((-879439/1000000),[1,9]),((255783/500000),[1,13]),((879439/1000000),[6,9]),((-255783/500000),[6,13]),((-879439/1000000),[7,8]),((255783/500000),[7,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,2,9,false⟩,61,38,903,900,879,0,0⟩,[((-879439/1000000),[1,9]),((786439/1000000),[1,13]),((-879439/1000000),[8,13]),((879439/1000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,4,9,false⟩,61,38,903,900,865,886,0⟩,[((-163807/1000000),[1]),((163807/1000000),[1,13]),((-879439/1000000),[3,9]),((77829/125000),[3,13]),((879439/1000000),[8]),((-879439/1000000),[8,13]),((879439/1000000),[9,12]),((-77829/125000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),6,0,1,false⟩,855,44,901,15,0,53,899⟩,[((120967/1000000),[]),((6707/31250),[0]),((-134531/250000),[0,6]),((93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,0,2,false⟩,889,875,26,29,888,877,8⟩,[((-434336111/6250000000),[]),((-5603/50000),[0,1]),((-93/1000),[1]),((-93/1000),[1,7]),((118647/250000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,1,2,false⟩,889,875,26,29,0,870,21⟩,[((-72147/250000),[0,1]),((-93/1000),[0,3]),((-93/1000),[0,6]),((118647/250000),[0,8]),((-93/1000),[1]),((-93/1000),[1,7]),((118647/250000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,1,6,false⟩,889,875,26,29,0,0,884⟩,[((-93/1000),[0,3]),((-95397/250000),[0,6]),((118647/250000),[0,8]),((93/1000),[3,7]),((-93/1000),[6]),((118647/250000),[6,9]),((-118647/250000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,2,9,false⟩,113,50,872,38,0,0,887⟩,[((93/1000),[1,5]),((-111659/200000),[1,9]),((93059/200000),[1,13]),((93/1000),[4,13]),((-93/1000),[5,12]),((-111659/200000),[8,13]),((111659/200000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,3,9,false⟩,113,50,872,38,885,0,43⟩,[((-93/1000),[1,2]),((93/1000),[1,13]),((-93/1000),[2,4]),((111659/200000),[2,8]),((-74459/200000),[2,12]),((93/1000),[4,13]),((93/1000),[5]),((-93/1000),[5,12]),((-111659/200000),[8,13]),((-111659/200000),[9]),((111659/200000),[9,12]),((74459/200000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,4,9,false⟩,113,50,872,38,886,0,106⟩,[((-93/1000),[1]),((93/1000),[1,13]),((93/1000),[3,5]),((-111659/200000),[3,9]),((74459/200000),[3,13]),((-93/1000),[4]),((93/1000),[4,13]),((-93/1000),[5,12]),((111659/200000),[8]),((-111659/200000),[8,13]),((111659/200000),[9,12]),((-74459/200000),[12])]⟩,
   ⟨.barycentric ⟨⟨(3,9,5),6,0,2,false⟩,81,821,42,859,876,879,9⟩,[((-15641056001631/1000000000000000),[]),((-70207/200000),[1,2]),((-21631/125000),[1,5]),((785266397867/1000000000000),[1,7]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 894,[((22983/100000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,1,5) false 893,[((351899/1000000),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (0,7,9) true 861,[((274881/1000000),[]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 32,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,5) true 896,[((-376181/1000000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,7,9) false 38,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 887,[((-43461/100000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (3,7,9) false 858,[((-37581/200000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,9) false 43,[((-347/500),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (1,2,4) true 21,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,9) true 883,[((-5816/15625),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,4,9) true 27,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) true 29,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 30,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,3) true 876,[((-242163/500000),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 900,[((-255783/500000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 11,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 879,[((-192091/250000),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,6) true 877,[((-39367/100000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,9) true 880,[((-95997/125000),[]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (0,5,9) true 891,[((-214999/1000000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,5,6) true 18,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 50,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,9) true 821,[((-70207/200000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (2,8,3,6,0) true false (.original (.scalar 60)),[((-603/1000),[1,7]),((-1023/1000),[6,11]),((1023/1000),[7,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,0,5,3) [6,7] true (.opposite [6,7] [] (139/10)),(0,3,9),(0,5,9),(3,5,9),true,true,false,(12927/10000),880,895⟩,[((-33774528513/125000000000),[]),((12927/10000),[2,4]),((-351829/1000000),[2,12]),((-131181/250000),[4,13]),((-12927/10000),[5]),((131181/250000),[5,12]),((351829/1000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),883,898⟩,[((-17752613/97656250),[]),((-83877/500000),[0,1]),((-160313/500000),[0,6]),((24419/50000),[0,12]),((5816/15625),[1,7]),((-20447/100000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (6,4,9,1) [7] true (.opposite [7] [] (149/20)),(1,4,6),(4,6,9),(1,6,9),false,false,true,(13857/20000),889,874⟩,[((-15196663701/250000000000),[]),((-564767/1000000),[0,3]),((-128083/1000000),[0,6]),((13857/20000),[0,12]),((90179/1000000),[3,7]),((118647/250000),[3,13]),((-90179/1000000),[6]),((109131/500000),[6,13]),((-109131/500000),[7,12]),((-118647/250000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (6,4,9,1) [7] true (.opposite [7] [] (149/20)),(1,4,6),(4,6,9),(1,6,9),false,false,true,(13857/20000),884,890⟩,[((-3161179651/25000000000),[]),((-33577/125000),[0,3]),((-212117/500000),[0,6]),((13857/20000),[0,12]),((-7361/250000),[3,7]),((14903/50000),[3,13]),((7361/250000),[6]),((39479/100000),[6,13]),((-39479/100000),[7,12]),((-14903/50000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,9,7,2) [6] true (.opposite [6] [] (149/20)),(2,3,9),(3,7,9),(2,3,7),true,false,true,(13857/20000),77,858⟩,[((-3094996115631591/20000000000000000),[]),((37581/200000),[1,2]),((-13857/20000),[1,9]),((100989/200000),[1,13]),((13070342211/100000000000),[2,8]),((-31860842211/100000000000),[2,12]),((-82355342211/100000000000),[8,13]),((-13070342211/100000000000),[9]),((82355342211/100000000000),[9,12]),((31860842211/100000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,9,7,2) [6] true (.opposite [6] [] (149/20)),(2,4,9),(4,7,9),(2,4,7),true,false,true,(13857/20000),882,48⟩,[((-13838121/200000000),[]),((93/1000),[1]),((-13857/20000),[1,9]),((11997/20000),[1,13]),((-10227/200000),[3,9]),((28827/200000),[3,13]),((10227/200000),[8]),((-148797/200000),[8,13]),((148797/200000),[9,12]),((-28827/200000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,9,7,2) [6] true (.opposite [6] [] (149/20)),(2,4,9),(4,7,9),(2,4,7),true,false,true,(13857/20000),886,902⟩,[((-84569674497/1000000000000),[]),((269259/1000000),[1]),((-13857/20000),[1,9]),((423591/1000000),[1,13]),((378767/1000000),[3,9]),((-27377/250000),[3,13]),((-378767/1000000),[8]),((-314083/1000000),[8,13]),((314083/1000000),[9,12]),((27377/250000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (9,7,2,8,3) true,(3,7,9),(3,8,9),(7,8,9),false,false,true,(1023/1000),854,864⟩,[((-23191833721/500000000000),[]),((-431413/500000),[2,8]),((289583/1000000),[2,10]),((573243/1000000),[2,12]),((1023/1000),[8,11]),((-80087/500000),[8,13]),((431413/500000),[9]),((-1023/1000),[9,10]),((80087/500000),[9,12]),((733417/1000000),[10,13]),((-289583/1000000),[11]),((-733417/1000000),[11,12]),((-573243/1000000),[13])]⟩]

def polynomialsRootpmmpmppmpp : List Polynomial := factorsRootpmmpmppmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpp) : ∀ p ∈ polynomialsRootpmmpmppmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmppmpp_sound S hp) (signsRootpmmpmppmpp_sound S hp) (recordsRootpmmpmppmpp_sound S hp)
  decide +kernel

def midRootpmmpmppmpp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(509763/1000000)),((105749/1000000),(355469/1000000)),((124199/250000),(19661/25000)),((44149/200000),(304901/500000)),((241161/1000000),(29113/50000)),((105863/250000),(383001/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootpmmpmppmpp : Box := [((192091/250000),(416333/500000)),((192091/250000),(430849/500000)),((138987/250000),(194749/250000)),((160861/250000),(429277/500000)),((6407/25000),(46589/125000)),((105749/1000000),(8363/50000)),((609413/1000000),(94401/125000)),((447637/1000000),(509751/1000000)),((320941/1000000),(72779/200000)),((85323/125000),(138941/200000)),((919433/1000000),1),((106559/1000000),(75501/200000)),((157157/1000000),(222763/1000000)),((974351/1000000),1)]

def cutsRootpmmpmppmpp : List Cut := [
   ⟨35,2,true,(550721/1000000)⟩,
   ⟨38,1,true,(192091/250000)⟩,
   ⟨38,13,true,(873697/1000000)⟩,
   ⟨40,12,false,(42131/100000)⟩,
   ⟨24,10,true,(901917/1000000)⟩,
   ⟨24,11,false,(119567/250000)⟩,
   ⟨31,12,true,(148581/1000000)⟩,
   ⟨32,0,false,(872753/1000000)⟩,
   ⟨19,5,false,(299117/1000000)⟩,
   ⟨20,4,false,(25353/50000)⟩,
   ⟨39,7,true,(447637/1000000)⟩,
   ⟨34,6,true,(143141/250000)⟩,
   ⟨34,7,false,(18843/31250)⟩,
   ⟨34,12,true,(77831/500000)⟩,
   ⟨34,13,true,(458391/500000)⟩,
   ⟨36,9,true,(116339/200000)⟩,
   ⟨26,8,false,(129987/250000)⟩,
   ⟨43,8,true,(139021/500000)⟩,
   ⟨33,9,true,(632703/1000000)⟩,
   ⟨41,4,true,(11573/50000)⟩,
   ⟨25,4,false,(503259/1000000)⟩,
   ⟨27,4,false,(396383/1000000)⟩,
   ⟨29,5,false,(8363/50000)⟩,
   ⟨29,12,false,(222763/1000000)⟩,
   ⟨29,13,true,(466211/500000)⟩,
   ⟨44,6,true,(29093/50000)⟩,
   ⟨21,8,false,(29863/62500)⟩,
   ⟨28,9,false,(30401/40000)⟩,
   ⟨42,4,true,(6407/25000)⟩,
   ⟨46,2,false,(872753/1000000)⟩,
   ⟨45,0,true,(192091/250000)⟩,
   ⟨45,1,false,(872753/1000000)⟩,
   ⟨48,2,true,(138987/250000)⟩,
   ⟨49,6,true,(609413/1000000)⟩,
   ⟨50,0,false,(839071/1000000)⟩,
   ⟨50,13,true,(941233/1000000)⟩,
   ⟨51,13,true,(23573/25000)⟩,
   ⟨52,8,false,(237163/500000)⟩,
   ⟨53,8,false,(93517/200000)⟩,
   ⟨54,8,false,(462787/1000000)⟩,
   ⟨55,8,false,(43639/100000)⟩,
   ⟨22,2,false,(839071/1000000)⟩,
   ⟨23,3,false,(872753/1000000)⟩,
   ⟨0,6,false,(780461/1000000)⟩,
   ⟨1,4,false,(393589/1000000)⟩,
   ⟨2,4,false,(97043/250000)⟩,
   ⟨3,4,false,(46589/125000)⟩,
   ⟨4,8,false,(419311/1000000)⟩,
   ⟨5,9,false,(145249/200000)⟩,
   ⟨6,8,false,(208273/500000)⟩,
   ⟨7,8,false,(100591/250000)⟩,
   ⟨8,8,false,(394557/1000000)⟩,
   ⟨9,8,false,(36921/100000)⟩,
   ⟨10,9,false,(176997/250000)⟩,
   ⟨11,6,false,(94401/125000)⟩,
   ⟨12,9,true,(632883/1000000)⟩,
   ⟨13,8,true,(282311/1000000)⟩,
   ⟨14,0,false,(416333/500000)⟩,
   ⟨14,3,false,(429277/500000)⟩,
   ⟨14,7,false,(509751/1000000)⟩,
   ⟨14,8,true,(320941/1000000)⟩,
   ⟨14,9,true,(85323/125000)⟩,
   ⟨15,8,false,(72779/200000)⟩,
   ⟨15,12,true,(157157/1000000)⟩,
   ⟨16,13,true,(95483/100000)⟩,
   ⟨17,9,false,(138941/200000)⟩,
   ⟨17,13,true,(974351/1000000)⟩,
   ⟨18,2,false,(194749/250000)⟩,
   ⟨47,11,false,(457623/1000000)⟩,
   ⟨37,11,true,(106559/1000000)⟩,
   ⟨24,1,false,(430849/500000)⟩,
   ⟨24,10,true,(919433/1000000)⟩,
   ⟨24,11,false,(75501/200000)⟩,
   ⟨30,3,true,(160861/250000)⟩]

theorem midRootpmmpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpp) : midRootpmmpmppmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmppmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmppmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpp) : boxRootpmmpmppmpp.Holds x := by
  have hb := midRootpmmpmppmpp_sound S hp
  have hf := factorsRootpmmpmppmpp_sound S hp
  have b0 : Box.Holds [((192091/250000),(872753/1000000)),((192091/250000),(872753/1000000)),((550721/1000000),(872753/1000000)),((122447/200000),(10993/12500)),((6407/25000),(396383/1000000)),((105749/1000000),(8363/50000)),((29093/50000),(19661/25000)),((447637/1000000),(18843/31250)),((139021/500000),(29863/62500)),((632703/1000000),(30401/40000)),((901917/1000000),1),((105749/1000000),(119567/250000)),((77831/500000),(222763/1000000)),((466211/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmppmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((192091/250000),(416333/500000)),((192091/250000),(872753/1000000)),((138987/250000),(839071/1000000)),((122447/200000),(429277/500000)),((6407/25000),(46589/125000)),((105749/1000000),(8363/50000)),((609413/1000000),(94401/125000)),((447637/1000000),(509751/1000000)),((320941/1000000),(72779/200000)),((85323/125000),(176997/250000)),((901917/1000000),1),((105749/1000000),(119567/250000)),((157157/1000000),(222763/1000000)),((23573/25000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmppmpp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((192091/250000),(416333/500000)),((192091/250000),(430849/500000)),((138987/250000),(194749/250000)),((160861/250000),(429277/500000)),((6407/25000),(46589/125000)),((105749/1000000),(8363/50000)),((609413/1000000),(94401/125000)),((447637/1000000),(509751/1000000)),((320941/1000000),(72779/200000)),((85323/125000),(138941/200000)),((919433/1000000),1),((106559/1000000),(75501/200000)),((157157/1000000),(222763/1000000)),((974351/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmppmpp.drop 64).take 10) (by decide +kernel)
  exact b2

theorem terminalRootpmmpmppmpp_checked : emptyBox polynomialsRootpmmpmppmpp[31]! boxRootpmmpmppmpp = true := by decide +kernel

theorem caseRootpmmpmppmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpp) : False :=
  by
  apply emptyBox_sound terminalRootpmmpmppmpp_checked (boxRootpmmpmppmpp_sound S hp)
  apply factorsRootpmmpmppmpp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmpmppmpp) (n := 31) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
