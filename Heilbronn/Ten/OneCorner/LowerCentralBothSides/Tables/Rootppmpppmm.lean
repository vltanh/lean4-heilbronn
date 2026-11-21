module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks2
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks3
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks4
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks5
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks6
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks7
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks8
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks9
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks10
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks11
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks12
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks13
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks14
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks15
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks16
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks17
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmm.Checks18

/-! Exact signed and affine deductions for rootppmpppmm. -/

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

theorem recordsRootppmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmm) : RecordsHold A recordsRootppmpppmm := by
  have hsigns := signsRootppmpppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppmm_sound S hp) (ancestorsRootppmpppmm_sound S hp) seedsRootppmpppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 12) :=
    S.run_area hsigns hbase areaRootppmpppmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 24) :=
    S.run_area hsigns h0 areaRootppmpppmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 36) :=
    S.run_area hsigns h1 areaRootppmpppmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 48) :=
    S.run_area hsigns h2 areaRootppmpppmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 60) :=
    S.run_area hsigns h3 areaRootppmpppmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 72) :=
    S.run_area hsigns h4 areaRootppmpppmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 84) :=
    S.run_area hsigns h5 areaRootppmpppmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 96) :=
    S.run_area hsigns h6 areaRootppmpppmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 108) :=
    S.run_area hsigns h7 areaRootppmpppmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 120) :=
    S.run_area hsigns h8 areaRootppmpppmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 132) :=
    S.run_area hsigns h9 areaRootppmpppmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 144) :=
    S.run_area hsigns h10 areaRootppmpppmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 156) :=
    S.run_area hsigns h11 areaRootppmpppmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 168) :=
    S.run_area hsigns h12 areaRootppmpppmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 180) :=
    S.run_area hsigns h13 areaRootppmpppmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 192) :=
    S.run_area hsigns h14 areaRootppmpppmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 204) :=
    S.run_area hsigns h15 areaRootppmpppmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 216) :=
    S.run_area hsigns h16 areaRootppmpppmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 228) :=
    S.run_area hsigns h17 areaRootppmpppmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 240) :=
    S.run_area hsigns h18 areaRootppmpppmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 252) :=
    S.run_area hsigns h19 areaRootppmpppmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 264) :=
    S.run_area hsigns h20 areaRootppmpppmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 276) :=
    S.run_area hsigns h21 areaRootppmpppmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 288) :=
    S.run_area hsigns h22 areaRootppmpppmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 300) :=
    S.run_area hsigns h23 areaRootppmpppmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 312) :=
    S.run_area hsigns h24 areaRootppmpppmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 324) :=
    S.run_area hsigns h25 areaRootppmpppmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 336) :=
    S.run_area hsigns h26 areaRootppmpppmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 348) :=
    S.run_area hsigns h27 areaRootppmpppmmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 360) :=
    S.run_area hsigns h28 areaRootppmpppmmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 372) :=
    S.run_area hsigns h29 areaRootppmpppmmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 384) :=
    S.run_area hsigns h30 areaRootppmpppmmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 396) :=
    S.run_area hsigns h31 areaRootppmpppmmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 408) :=
    S.run_area hsigns h32 areaRootppmpppmmSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 420) :=
    S.run_area hsigns h33 areaRootppmpppmmSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 432) :=
    S.run_area hsigns h34 areaRootppmpppmmSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 444) :=
    S.run_area hsigns h35 areaRootppmpppmmSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 456) :=
    S.run_area hsigns h36 areaRootppmpppmmSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 468) :=
    S.run_area hsigns h37 areaRootppmpppmmSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 480) :=
    S.run_area hsigns h38 areaRootppmpppmmSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 492) :=
    S.run_area hsigns h39 areaRootppmpppmmSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 504) :=
    S.run_area hsigns h40 areaRootppmpppmmSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 516) :=
    S.run_area hsigns h41 areaRootppmpppmmSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 528) :=
    S.run_area hsigns h42 areaRootppmpppmmSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 540) :=
    S.run_area hsigns h43 areaRootppmpppmmSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 552) :=
    S.run_area hsigns h44 areaRootppmpppmmSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 564) :=
    S.run_area hsigns h45 areaRootppmpppmmSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 576) :=
    S.run_area hsigns h46 areaRootppmpppmmSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 588) :=
    S.run_area hsigns h47 areaRootppmpppmmSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 600) :=
    S.run_area hsigns h48 areaRootppmpppmmSlice49
  have h50 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 612) :=
    S.run_area hsigns h49 areaRootppmpppmmSlice50
  have h51 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 624) :=
    S.run_area hsigns h50 areaRootppmpppmmSlice51
  have h52 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 636) :=
    S.run_area hsigns h51 areaRootppmpppmmSlice52
  have h53 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 648) :=
    S.run_area hsigns h52 areaRootppmpppmmSlice53
  have h54 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 660) :=
    S.run_area hsigns h53 areaRootppmpppmmSlice54
  have h55 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 672) :=
    S.run_area hsigns h54 areaRootppmpppmmSlice55
  have h56 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 684) :=
    S.run_area hsigns h55 areaRootppmpppmmSlice56
  have h57 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 696) :=
    S.run_area hsigns h56 areaRootppmpppmmSlice57
  have h58 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 708) :=
    S.run_area hsigns h57 areaRootppmpppmmSlice58
  have h59 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 720) :=
    S.run_area hsigns h58 areaRootppmpppmmSlice59
  have h60 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 732) :=
    S.run_area hsigns h59 areaRootppmpppmmSlice60
  have h61 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 744) :=
    S.run_area hsigns h60 areaRootppmpppmmSlice61
  have h62 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 756) :=
    S.run_area hsigns h61 areaRootppmpppmmSlice62
  have h63 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 768) :=
    S.run_area hsigns h62 areaRootppmpppmmSlice63
  have h64 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 780) :=
    S.run_area hsigns h63 areaRootppmpppmmSlice64
  have h65 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 792) :=
    S.run_area hsigns h64 areaRootppmpppmmSlice65
  have h66 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 804) :=
    S.run_area hsigns h65 areaRootppmpppmmSlice66
  have h67 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 816) :=
    S.run_area hsigns h66 areaRootppmpppmmSlice67
  have h68 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 828) :=
    S.run_area hsigns h67 areaRootppmpppmmSlice68
  have h69 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 840) :=
    S.run_area hsigns h68 areaRootppmpppmmSlice69
  have h70 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 852) :=
    S.run_area hsigns h69 areaRootppmpppmmSlice70
  have h71 : RecordsHold A (recordsThrough seedsRootppmpppmm stepsRootppmpppmm 857) :=
    S.run_area hsigns h70 areaRootppmpppmmSlice71
  exact h71

def factorsRootppmpppmm : List PhysicalFactor := [
   ⟨.quadArea (1,0,4,9) false (.original (.scalar 48)) [7] 873 1 20 897,[((-46170129/1000000000),[]),((-598227/1000000),[0,3]),((12089/15625),[0,12]),((598227/1000000),[3,13]),((-598227/1000000),[12])]⟩,
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 907)) [6,7] 13 886 20 29,[((-32271/500000),[]),((-2267/125000),[0,1]),((-839849/1000000),[0,3]),((171597/200000),[0,12]),((2267/125000),[1,13]),((839849/1000000),[3,13]),((-839849/1000000),[12])]⟩,
   ⟨.quadArea (9,2,8,4) true (.original (.scalar 59)) [6,7] 35 29 904 28,[((-16981116843/500000000000),[]),((-407101/500000),[1]),((77373/100000),[1,11]),((5059/125000),[1,13]),((-407101/500000),[3,11]),((407101/500000),[10]),((-5059/125000),[10,13]),((5059/125000),[11,12])]⟩,
   ⟨.endpoint (2,4,6) true 917,[((356553/1000000),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,2,3) true 56,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,2,4) true 907,[((171597/200000),[]),(1,[0,1]),((-1),[0,3]),((-1),[1])]⟩,
   ⟨.endpoint (0,2,5) true 894,[((32021/125000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 874,[((56679/125000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (2,3,8) false 26,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,9) true 29,[((-347/500),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,4,5) true 899,[((-354981/1000000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,7,9) true 902,[((-323837/1000000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 901,[((-301701/1000000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,8) false 31,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,7) false 32,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 33,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 38,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,5) true 877,[((165761/250000),[]),((-1),[2,3]),(1,[2,4]),(1,[3,5]),((-1),[4]),((-1),[5])]⟩,
   ⟨.endpoint (3,4,6) true 919,[((849039/1000000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,6) false 39,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 914,[((-28699/250000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,5,6) true 40,[((-93/1000),[]),(1,[3,5]),((-1),[3,7]),((-1),[4]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.endpoint (4,6,7) false 42,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 903,[((-324177/1000000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,4) true 16,[((721/1000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,4,7) false 19,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 20,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 22,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,6) true 892,[((-92367/500000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,9) true 911,[((-107781/1000000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,4) true 2,[((-347/500),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 5,[((-347/500),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 895,[((-36283/125000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,4,7) true 9,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,9) true 897,[((-505227/1000000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,4,6) false 890,[((-8103/40000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,2) false 906,[((-496453/1000000),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,3) false 85,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 918,[((-77633/250000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 909,[((-82749/500000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 916,[((-77633/250000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 881,[((-185859/1000000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,6) true 10,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 915,[((-53047/250000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,6,7) true 912,[((-104443/1000000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.quadSupport (1,2,4,9) false (.original (.scalar 907)) [6,7] (.opposite [] [6,7] (139/10)),[((86943/200000),[0,1]),((-12927/10000),[0,3]),((171597/200000),[0,12]),((-86943/200000),[1,13]),((12927/10000),[3,13]),((-12927/10000),[12])]⟩]

def polynomialsRootppmpppmm : List Polynomial := factorsRootppmpppmm.map PhysicalFactor.polynomial

theorem factorsRootppmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmm) : ∀ p ∈ polynomialsRootppmpppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpppmm_sound S hp) (signsRootppmpppmm_sound S hp) (recordsRootppmpppmm_sound S hp)
  decide +kernel

def midRootppmpppmm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((154401/1000000),(617011/1000000)),((105749/1000000),(567789/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((53563/250000),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmpppmm : Box := [((816891/1000000),(851211/1000000)),((816891/1000000),(33161/40000)),((618287/1000000),(655167/1000000)),((802357/1000000),(33161/40000)),((147723/500000),(189653/500000)),((112179/1000000),(48333/250000)),((543337/1000000),(123151/200000)),((101087/250000),(257479/500000)),((273163/500000),(305613/500000)),((837127/1000000),(849/1000)),((989423/1000000),1),((56059/500000),(29977/200000)),((54571/500000),(135477/1000000)),((242951/250000),1)]

def cutsRootppmpppmm : List Cut := [
   ⟨30,1,true,(347/500)⟩,
   ⟨38,0,true,(564511/1000000)⟩,
   ⟨39,0,true,(347/500)⟩,
   ⟨36,3,true,(610937/1000000)⟩,
   ⟨36,12,false,(374213/1000000)⟩,
   ⟨8,2,true,(40967/100000)⟩,
   ⟨8,10,true,(209123/250000)⟩,
   ⟨8,11,false,(287919/500000)⟩,
   ⟨4,2,false,(146581/200000)⟩,
   ⟨9,3,true,(24501/31250)⟩,
   ⟨9,12,false,(1159/6250)⟩,
   ⟨16,11,false,(252251/500000)⟩,
   ⟨24,2,false,(364219/500000)⟩,
   ⟨26,13,true,(83653/100000)⟩,
   ⟨6,5,false,(369119/1000000)⟩,
   ⟨17,4,false,(108079/200000)⟩,
   ⟨42,4,true,(188117/1000000)⟩,
   ⟨34,7,true,(66011/200000)⟩,
   ⟨7,7,false,(653361/1000000)⟩,
   ⟨20,6,false,(163129/200000)⟩,
   ⟨18,6,false,(193351/250000)⟩,
   ⟨23,7,false,(581021/1000000)⟩,
   ⟨43,6,true,(352973/1000000)⟩,
   ⟨31,1,true,(160907/200000)⟩,
   ⟨31,9,true,(789139/1000000)⟩,
   ⟨27,8,true,(84197/250000)⟩,
   ⟨27,13,true,(84883/100000)⟩,
   ⟨40,8,true,(352973/1000000)⟩,
   ⟨46,6,true,(381039/1000000)⟩,
   ⟨15,6,true,(217877/500000)⟩,
   ⟨11,8,true,(474659/1000000)⟩,
   ⟨45,4,true,(59843/250000)⟩,
   ⟨14,6,false,(689813/1000000)⟩,
   ⟨10,4,false,(524459/1000000)⟩,
   ⟨12,4,false,(503473/1000000)⟩,
   ⟨44,4,true,(5473/20000)⟩,
   ⟨3,6,true,(436069/1000000)⟩,
   ⟨47,6,true,(454263/1000000)⟩,
   ⟨37,6,true,(115337/250000)⟩,
   ⟨49,0,true,(160907/200000)⟩,
   ⟨0,13,true,(883749/1000000)⟩,
   ⟨51,13,true,(885441/1000000)⟩,
   ⟨1,13,true,(455513/500000)⟩,
   ⟨50,2,false,(344107/500000)⟩,
   ⟨2,10,true,(849363/1000000)⟩,
   ⟨8,1,false,(420167/500000)⟩,
   ⟨8,2,true,(581537/1000000)⟩,
   ⟨8,10,true,(969701/1000000)⟩,
   ⟨8,11,false,(106213/500000)⟩,
   ⟨9,3,true,(397871/500000)⟩,
   ⟨5,3,false,(870971/1000000)⟩,
   ⟨16,3,false,(856553/1000000)⟩,
   ⟨26,0,false,(43807/50000)⟩,
   ⟨26,13,true,(58577/62500)⟩,
   ⟨33,5,true,(11067/100000)⟩,
   ⟨6,5,false,(159203/500000)⟩,
   ⟨17,4,false,(84923/200000)⟩,
   ⟨34,7,true,(69083/200000)⟩,
   ⟨7,7,false,(140899/250000)⟩,
   ⟨31,9,true,(412931/500000)⟩,
   ⟨27,0,false,(218393/250000)⟩,
   ⟨27,8,true,(243661/500000)⟩,
   ⟨27,13,true,(473821/500000)⟩,
   ⟨15,6,true,(487057/1000000)⟩,
   ⟨11,8,true,(7971/15625)⟩,
   ⟨45,5,false,(300399/1000000)⟩,
   ⟨45,7,true,(172983/500000)⟩,
   ⟨35,8,false,(40367/62500)⟩,
   ⟨14,6,false,(65453/100000)⟩,
   ⟨44,4,true,(28091/100000)⟩,
   ⟨48,3,false,(420167/500000)⟩,
   ⟨50,2,false,(134741/200000)⟩,
   ⟨32,11,true,(11067/100000)⟩,
   ⟨41,12,true,(106459/1000000)⟩,
   ⟨8,1,false,(104353/125000)⟩,
   ⟨8,2,true,(293229/500000)⟩,
   ⟨8,10,true,(487343/500000)⟩,
   ⟨8,11,false,(197917/1000000)⟩,
   ⟨9,3,true,(4991/6250)⟩,
   ⟨9,12,false,(73167/500000)⟩,
   ⟨26,0,false,(218319/250000)⟩,
   ⟨33,5,true,(557/5000)⟩,
   ⟨17,4,false,(416601/1000000)⟩,
   ⟨34,7,true,(173847/500000)⟩,
   ⟨23,7,false,(558267/1000000)⟩,
   ⟨31,9,true,(51957/62500)⟩,
   ⟨27,0,false,(215811/250000)⟩,
   ⟨27,13,true,(47647/50000)⟩,
   ⟨25,9,false,(857683/1000000)⟩,
   ⟨15,6,true,(493169/1000000)⟩,
   ⟨11,8,true,(129017/250000)⟩,
   ⟨45,5,false,(35377/125000)⟩,
   ⟨45,7,true,(355109/1000000)⟩,
   ⟨35,8,false,(627741/1000000)⟩,
   ⟨14,6,false,(320327/500000)⟩,
   ⟨44,4,true,(17733/62500)⟩,
   ⟨47,6,true,(24731/50000)⟩,
   ⟨37,7,false,(548587/1000000)⟩,
   ⟨48,3,false,(104353/125000)⟩,
   ⟨50,2,false,(41961/62500)⟩,
   ⟨32,11,true,(557/5000)⟩,
   ⟨41,12,true,(107733/1000000)⟩,
   ⟨8,1,false,(416961/500000)⟩,
   ⟨8,2,true,(146797/250000)⟩,
   ⟨8,10,true,(975489/1000000)⟩,
   ⟨8,11,false,(48897/250000)⟩,
   ⟨9,3,true,(800143/1000000)⟩,
   ⟨9,12,false,(17603/125000)⟩,
   ⟨33,5,true,(111521/1000000)⟩,
   ⟨17,4,false,(207021/500000)⟩,
   ⟨31,1,true,(202289/250000)⟩,
   ⟨31,9,true,(208053/250000)⟩,
   ⟨27,0,false,(85753/100000)⟩,
   ⟨27,13,true,(191487/200000)⟩,
   ⟨25,9,false,(853259/1000000)⟩,
   ⟨15,6,true,(63049/125000)⟩,
   ⟨15,7,true,(362591/1000000)⟩,
   ⟨11,8,true,(261143/500000)⟩,
   ⟨45,5,false,(265941/1000000)⟩,
   ⟨35,8,false,(309661/500000)⟩,
   ⟨14,6,false,(126747/200000)⟩,
   ⟨44,4,true,(57217/200000)⟩,
   ⟨37,7,false,(269427/500000)⟩,
   ⟨48,3,false,(416961/500000)⟩,
   ⟨49,0,true,(202289/250000)⟩,
   ⟨50,2,false,(665777/1000000)⟩,
   ⟨32,11,true,(111521/1000000)⟩,
   ⟨41,12,true,(108451/1000000)⟩,
   ⟨8,1,false,(52013/62500)⟩,
   ⟨8,2,true,(59883/100000)⟩,
   ⟨8,10,true,(980809/1000000)⟩,
   ⟨8,11,false,(44617/250000)⟩,
   ⟨9,3,true,(100141/125000)⟩,
   ⟨9,12,false,(69961/500000)⟩,
   ⟨33,5,true,(447/4000)⟩,
   ⟨17,4,false,(401527/1000000)⟩,
   ⟨31,1,true,(101669/125000)⟩,
   ⟨31,9,true,(416963/500000)⟩,
   ⟨27,0,false,(10681/12500)⟩,
   ⟨27,13,true,(963657/1000000)⟩,
   ⟨25,9,false,(851031/1000000)⟩,
   ⟨15,6,true,(103139/200000)⟩,
   ⟨15,7,true,(94371/250000)⟩,
   ⟨11,8,true,(105377/200000)⟩,
   ⟨45,5,false,(11961/50000)⟩,
   ⟨35,8,false,(308347/500000)⟩,
   ⟨14,6,false,(78417/125000)⟩,
   ⟨44,4,true,(143789/500000)⟩,
   ⟨37,7,false,(132551/250000)⟩,
   ⟨48,3,false,(52013/62500)⟩,
   ⟨49,0,true,(101669/125000)⟩,
   ⟨50,2,false,(660429/1000000)⟩,
   ⟨32,11,true,(447/4000)⟩,
   ⟨41,12,true,(54419/500000)⟩,
   ⟨8,1,false,(415251/500000)⟩,
   ⟨8,2,true,(305007/500000)⟩,
   ⟨8,10,true,(985751/1000000)⟩,
   ⟨8,11,false,(32433/200000)⟩,
   ⟨9,3,true,(400897/500000)⟩,
   ⟨9,12,false,(4319/31250)⟩,
   ⟨33,5,true,(5599/50000)⟩,
   ⟨17,4,false,(3891/10000)⟩,
   ⟨31,1,true,(815481/1000000)⟩,
   ⟨31,9,true,(835639/1000000)⟩,
   ⟨27,0,false,(106639/125000)⟩,
   ⟨27,13,true,(968089/1000000)⟩,
   ⟨25,8,true,(26707/50000)⟩,
   ⟨25,9,false,(850211/1000000)⟩,
   ⟨15,6,true,(524531/1000000)⟩,
   ⟨15,7,true,(389363/1000000)⟩,
   ⟨45,5,false,(27001/125000)⟩,
   ⟨45,7,true,(389969/1000000)⟩,
   ⟨35,8,false,(614553/1000000)⟩,
   ⟨14,6,false,(155517/250000)⟩,
   ⟨44,4,true,(144477/500000)⟩,
   ⟨37,7,false,(523193/1000000)⟩,
   ⟨48,3,false,(415251/500000)⟩,
   ⟨49,0,true,(815481/1000000)⟩,
   ⟨50,2,false,(8217/12500)⟩,
   ⟨32,11,true,(5599/50000)⟩,
   ⟨41,12,true,(27253/250000)⟩,
   ⟨8,1,false,(829477/1000000)⟩,
   ⟨8,2,true,(615993/1000000)⟩,
   ⟨8,10,true,(247097/250000)⟩,
   ⟨8,11,false,(153347/1000000)⟩,
   ⟨9,3,true,(802139/1000000)⟩,
   ⟨9,12,false,(68251/500000)⟩,
   ⟨33,5,true,(56059/500000)⟩,
   ⟨17,4,false,(7643/20000)⟩,
   ⟨31,1,true,(816267/1000000)⟩,
   ⟨31,9,true,(836671/1000000)⟩,
   ⟨27,0,false,(852097/1000000)⟩,
   ⟨27,13,true,(970569/1000000)⟩,
   ⟨25,8,true,(54217/100000)⟩,
   ⟨25,9,false,(424781/500000)⟩,
   ⟨15,6,true,(106167/200000)⟩,
   ⟨15,7,true,(198997/500000)⟩,
   ⟨45,4,true,(29151/100000)⟩,
   ⟨45,5,false,(201453/1000000)⟩,
   ⟨45,7,true,(3991/10000)⟩,
   ⟨35,8,false,(612563/1000000)⟩,
   ⟨14,6,false,(618109/1000000)⟩,
   ⟨21,6,true,(133589/250000)⟩,
   ⟨37,7,false,(518033/1000000)⟩,
   ⟨48,3,false,(829477/1000000)⟩,
   ⟨49,0,true,(816267/1000000)⟩,
   ⟨50,2,false,(328027/500000)⟩,
   ⟨32,11,true,(56059/500000)⟩,
   ⟨41,12,true,(54571/500000)⟩,
   ⟨8,1,false,(33161/40000)⟩,
   ⟨8,2,true,(618287/1000000)⟩,
   ⟨8,10,true,(989423/1000000)⟩,
   ⟨8,11,false,(29977/200000)⟩,
   ⟨9,3,true,(802357/1000000)⟩,
   ⟨9,12,false,(135477/1000000)⟩,
   ⟨33,5,true,(112179/1000000)⟩,
   ⟨17,4,false,(189653/500000)⟩,
   ⟨31,1,true,(816891/1000000)⟩,
   ⟨31,9,true,(837127/1000000)⟩,
   ⟨27,0,false,(425659/500000)⟩,
   ⟨27,13,true,(242951/250000)⟩,
   ⟨25,8,true,(273163/500000)⟩,
   ⟨25,9,false,(849/1000)⟩,
   ⟨15,6,true,(267657/500000)⟩,
   ⟨15,7,true,(101087/250000)⟩,
   ⟨45,4,true,(147723/500000)⟩,
   ⟨45,5,false,(48333/250000)⟩,
   ⟨35,8,false,(305613/500000)⟩,
   ⟨14,6,false,(123151/200000)⟩,
   ⟨21,6,true,(543337/1000000)⟩,
   ⟨37,7,false,(257479/500000)⟩,
   ⟨48,3,false,(33161/40000)⟩,
   ⟨49,0,true,(816891/1000000)⟩,
   ⟨50,0,false,(851211/1000000)⟩,
   ⟨50,2,false,(655167/1000000)⟩]

theorem midRootppmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmm) : midRootppmpppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmm) : boxRootppmpppmm.Holds x := by
  have hb := midRootppmpppmm_sound S hp
  have hf := factorsRootppmpppmm_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((160907/200000),(879439/1000000)),((40967/100000),(364219/500000)),((24501/31250),(10993/12500)),((59843/250000),(108079/200000)),((105749/1000000),(369119/1000000)),((217877/500000),(193351/250000)),((66011/200000),(581021/1000000)),((474659/1000000),(332807/500000)),((789139/1000000),(86261/100000)),((209123/250000),1),((105749/1000000),(252251/500000)),((10571/100000),(1159/6250)),((84883/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpppmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((160907/200000),(218393/250000)),((160907/200000),(420167/500000)),((581537/1000000),(344107/500000)),((397871/500000),(856553/1000000)),((5473/20000),(84923/200000)),((11067/100000),(159203/500000)),((487057/1000000),(689813/1000000)),((69083/200000),(140899/250000)),((243661/500000),(332807/500000)),((412931/500000),(86261/100000)),((969701/1000000),1),((105749/1000000),(106213/500000)),((10571/100000),(1159/6250)),((473821/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmpppmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((160907/200000),(215811/250000)),((160907/200000),(104353/125000)),((293229/500000),(134741/200000)),((4991/6250),(420167/500000)),((17733/62500),(416601/1000000)),((557/5000),(35377/125000)),((493169/1000000),(320327/500000)),((355109/1000000),(558267/1000000)),((129017/250000),(627741/1000000)),((51957/62500),(857683/1000000)),((487343/500000),1),((11067/100000),(197917/1000000)),((106459/1000000),(73167/500000)),((47647/50000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppmpppmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((202289/250000),(85753/100000)),((202289/250000),(416961/500000)),((146797/250000),(665777/1000000)),((800143/1000000),(416961/500000)),((57217/200000),(207021/500000)),((111521/1000000),(265941/1000000)),((63049/125000),(126747/200000)),((362591/1000000),(269427/500000)),((261143/500000),(309661/500000)),((208053/250000),(853259/1000000)),((975489/1000000),1),((111521/1000000),(48897/250000)),((108451/1000000),(17603/125000)),((191487/200000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppmpppmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((101669/125000),(10681/12500)),((101669/125000),(415251/500000)),((305007/500000),(660429/1000000)),((400897/500000),(52013/62500)),((143789/500000),(401527/1000000)),((447/4000),(11961/50000)),((103139/200000),(78417/125000)),((94371/250000),(132551/250000)),((105377/200000),(308347/500000)),((416963/500000),(851031/1000000)),((985751/1000000),1),((447/4000),(32433/200000)),((54419/500000),(4319/31250)),((963657/1000000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppmpppmm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((815481/1000000),(852097/1000000)),((816267/1000000),(829477/1000000)),((615993/1000000),(8217/12500)),((802139/1000000),(415251/500000)),((144477/500000),(7643/20000)),((56059/500000),(27001/125000)),((524531/1000000),(155517/250000)),((389969/1000000),(523193/1000000)),((26707/50000),(614553/1000000)),((836671/1000000),(850211/1000000)),((247097/250000),1),((5599/50000),(153347/1000000)),((27253/250000),(68251/500000)),((968089/1000000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootppmpppmm.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((816267/1000000),(425659/500000)),((816891/1000000),(33161/40000)),((618287/1000000),(328027/500000)),((802357/1000000),(829477/1000000)),((29151/100000),(189653/500000)),((112179/1000000),(201453/1000000)),((267657/500000),(618109/1000000)),((3991/10000),(518033/1000000)),((273163/500000),(612563/1000000)),((837127/1000000),(849/1000)),((989423/1000000),1),((56059/500000),(29977/200000)),((54571/500000),(135477/1000000)),((242951/250000),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootppmpppmm.drop 192).take 32) (by decide +kernel)
  have b7 : Box.Holds [((816891/1000000),(851211/1000000)),((816891/1000000),(33161/40000)),((618287/1000000),(655167/1000000)),((802357/1000000),(33161/40000)),((147723/500000),(189653/500000)),((112179/1000000),(48333/250000)),((543337/1000000),(123151/200000)),((101087/250000),(257479/500000)),((273163/500000),(305613/500000)),((837127/1000000),(849/1000)),((989423/1000000),1),((56059/500000),(29977/200000)),((54571/500000),(135477/1000000)),((242951/250000),1)] x :=
    refineBox_sound b6 hf (cs := (cutsRootppmpppmm.drop 224).take 11) (by decide +kernel)
  exact b7

def combinationRootppmpppmm : Combination := ⟨[.coordinate 1 true,.coordinate 9 false,.coordinate 0 true,.coordinate 8 false,.coordinate 2 true,.coordinate 4 false,.coordinate 3 true,.coordinate 5 true,.coordinate 1 false,.coordinate 6 true,.coordinate 11 false,.coordinate 7 true,.coordinate 8 true,.coordinate 10 true,.coordinate 13 true,.coordinate 0 false,.coordinate 5 false,.coordinate 10 false,.coordinate 6 false,.physical 48,.coordinate 2 false,.coordinate 4 true,.coordinate 7 false,.coordinate 9 true,.coordinate 3 false,.coordinate 13 false,.coordinate 12 true,.physical 49,.coordinate 11 true,.coordinate 12 false,.physical 8,.physical 26,.physical 13,.physical 17,.physical 29,.physical 31,.physical 25,.physical 19,.physical 45,.physical 35,.physical 14,.physical 28,.physical 22,.physical 21,.physical 50],
   [(8,[0,1]),
    (7,[0,2,3]),
    (34,[0,4,5]),
    (3,[0,3,6]),
    (7,[0,1,6]),
    (28,[0,7,8]),
    (3,[0,5,7]),
    (2,[0,3,7]),
    (7,[0,1,9]),
    (32,[0,9,10]),
    (6,[0,8,11]),
    (8,[0,1,12]),
    (11,[0,1,13]),
    (4,[0,1,14]),
    (14,[0,10,14]),
    (3,[0,1,15]),
    (14,[0,5,10]),
    (14,[0,1,16]),
    (5,[4,5,6]),
    (13,[4,6,17]),
    (5,[4,5,7]),
    (1,[4,7,18]),
    (10,[4,14,17]),
    (15,[4,17,18]),
    (5,[4,18,19]),
    (7,[6,7,16]),
    (1,[6,7,19]),
    (16,[5,6,11]),
    (1,[6,14,19]),
    (4,[1,6,15]),
    (1,[6,19,20]),
    (1,[1,6,19]),
    (11,[21,21,22]),
    (3,[10,21,21]),
    (10,[9,20,21]),
    (10,[12,21,22]),
    (5,[8,21,23]),
    (5,[21,22,23]),
    (5,[13,20,21]),
    (4,[14,20,21]),
    (47,[8,21,22]),
    (17,[21,22,24]),
    (8,[10,18,21]),
    (4,[10,19,21]),
    (34,[7,8,9]),
    (4,[7,8,11]),
    (3,[7,12,24]),
    (4,[7,13,25]),
    (41,[9,15,17]),
    (5,[9,15,25]),
    (9,[9,20,25]),
    (21,[1,9,17]),
    (11,[3,11,12]),
    (21,[11,12,17]),
    (2,[11,12,25]),
    (6,[12,15,26]),
    (3,[3,12,15]),
    (7,[12,15,17]),
    (3,[12,24,27]),
    (11,[1,12,18]),
    (4,[8,23,27]),
    (3,[23,24,25]),
    (6,[13,24,25]),
    (3,[13,18,25]),
    (2,[13,19,22]),
    (4,[5,25,28]),
    (4,[3,14,15]),
    (2,[1,14,18]),
    (10,[14,19,22]),
    (13,[15,17,24]),
    (4,[15,24,25]),
    (26,[1,5,15]),
    (44,[5,15,17]),
    (5,[5,15,25]),
    (100,[8,20,24]),
    (1,[8,24,25]),
    (7,[8,24,27]),
    (3,[8,19,22]),
    (18,[8,10,19]),
    (5,[5,20,25]),
    (36,[16,17,24]),
    (11,[16,24,25]),
    (4,[1,18,24]),
    (2,[1,17,24]),
    (36,[5,17,22]),
    (1,[5,22,25]),
    (2,[3,16,19]),
    (5,[1,16,19]),
    (28,[16,17,19]),
    (3,[17,22,29]),
    (2,[1,3,19]),
    (6,[1,19,29]),
    (9,[30]),
    (13,[6,30]),
    (23,[9,30]),
    (10,[14,30]),
    (34,[5,30]),
    (6,[17,31]),
    (3,[32]),
    (4,[6,32]),
    (8,[9,32]),
    (4,[14,32]),
    (28,[8,32]),
    (3,[5,32]),
    (7,[7,33]),
    (3,[17,34]),
    (1,[35]),
    (3,[6,35]),
    (4,[9,35]),
    (4,[14,35]),
    (15,[16,35]),
    (6,[29,35]),
    (2,[27,35]),
    (5,[36]),
    (3,[12,36]),
    (7,[13,36]),
    (4,[14,36]),
    (7,[8,36]),
    (6,[29,36]),
    (3,[37]),
    (5,[6,37]),
    (39,[13,37]),
    (9,[14,37]),
    (10,[5,37]),
    (1,[16,37]),
    (6,[38]),
    (4,[6,38]),
    (1,[21,38]),
    (60,[13,38]),
    (5,[14,38]),
    (42,[8,38]),
    (1,[16,38]),
    (3,[11,39]),
    (5,[15,39]),
    (3,[40]),
    (5,[21,40]),
    (6,[12,40]),
    (11,[13,40]),
    (1,[14,40]),
    (3,[8,40]),
    (3,[24,40]),
    (4,[16,40]),
    (44,[17,41]),
    (5,[25,41]),
    (4,[42]),
    (5,[12,42]),
    (9,[13,42]),
    (2,[14,42]),
    (1,[24,42]),
    (5,[43]),
    (1,[6,43]),
    (5,[12,43]),
    (5,[23,43]),
    (59,[13,43]),
    (11,[14,43]),
    (1,[44]),
    (1,[6,44]),
    (1,[13,44])]⟩

theorem terminalRootppmpppmm_checked : combinationRootppmpppmm.check polynomialsRootppmpppmm boxRootppmpppmm = true := by decide +kernel

theorem caseRootppmpppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpppmm) : False :=
  Combination.false_of_check (boxRootppmpppmm_sound S hp) (factorsRootppmpppmm_sound S hp) terminalRootppmpppmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
