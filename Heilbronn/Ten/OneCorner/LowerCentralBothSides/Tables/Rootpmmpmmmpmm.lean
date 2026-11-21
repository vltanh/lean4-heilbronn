module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks2
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks3
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks4
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks5
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks6
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks7
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks8
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks9
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks10
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks11
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks12
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks13
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks14
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks15
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks16
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks17
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks18
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmm.Checks19

/-! Exact signed and affine deductions for rootpmmpmmmpmm. -/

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

theorem recordsRootpmmpmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmm) : RecordsHold A recordsRootpmmpmmmpmm := by
  have hsigns := signsRootpmmpmmmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpmm_sound S hp) (ancestorsRootpmmpmmmpmm_sound S hp) seedsRootpmmpmmmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 12) :=
    S.run_area hsigns hbase areaRootpmmpmmmpmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 24) :=
    S.run_area hsigns h0 areaRootpmmpmmmpmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 36) :=
    S.run_area hsigns h1 areaRootpmmpmmmpmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 48) :=
    S.run_area hsigns h2 areaRootpmmpmmmpmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 60) :=
    S.run_area hsigns h3 areaRootpmmpmmmpmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 72) :=
    S.run_area hsigns h4 areaRootpmmpmmmpmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 84) :=
    S.run_area hsigns h5 areaRootpmmpmmmpmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 96) :=
    S.run_area hsigns h6 areaRootpmmpmmmpmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 108) :=
    S.run_area hsigns h7 areaRootpmmpmmmpmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 120) :=
    S.run_area hsigns h8 areaRootpmmpmmmpmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 132) :=
    S.run_area hsigns h9 areaRootpmmpmmmpmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 144) :=
    S.run_area hsigns h10 areaRootpmmpmmmpmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 156) :=
    S.run_area hsigns h11 areaRootpmmpmmmpmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 168) :=
    S.run_area hsigns h12 areaRootpmmpmmmpmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 180) :=
    S.run_area hsigns h13 areaRootpmmpmmmpmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 192) :=
    S.run_area hsigns h14 areaRootpmmpmmmpmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 204) :=
    S.run_area hsigns h15 areaRootpmmpmmmpmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 216) :=
    S.run_area hsigns h16 areaRootpmmpmmmpmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 228) :=
    S.run_area hsigns h17 areaRootpmmpmmmpmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 240) :=
    S.run_area hsigns h18 areaRootpmmpmmmpmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 252) :=
    S.run_area hsigns h19 areaRootpmmpmmmpmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 264) :=
    S.run_area hsigns h20 areaRootpmmpmmmpmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 276) :=
    S.run_area hsigns h21 areaRootpmmpmmmpmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 288) :=
    S.run_area hsigns h22 areaRootpmmpmmmpmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 300) :=
    S.run_area hsigns h23 areaRootpmmpmmmpmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 312) :=
    S.run_area hsigns h24 areaRootpmmpmmmpmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 324) :=
    S.run_area hsigns h25 areaRootpmmpmmmpmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 336) :=
    S.run_area hsigns h26 areaRootpmmpmmmpmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 348) :=
    S.run_area hsigns h27 areaRootpmmpmmmpmmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 360) :=
    S.run_area hsigns h28 areaRootpmmpmmmpmmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 372) :=
    S.run_area hsigns h29 areaRootpmmpmmmpmmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 384) :=
    S.run_area hsigns h30 areaRootpmmpmmmpmmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 396) :=
    S.run_area hsigns h31 areaRootpmmpmmmpmmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 408) :=
    S.run_area hsigns h32 areaRootpmmpmmmpmmSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 420) :=
    S.run_area hsigns h33 areaRootpmmpmmmpmmSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 432) :=
    S.run_area hsigns h34 areaRootpmmpmmmpmmSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 444) :=
    S.run_area hsigns h35 areaRootpmmpmmmpmmSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 456) :=
    S.run_area hsigns h36 areaRootpmmpmmmpmmSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 468) :=
    S.run_area hsigns h37 areaRootpmmpmmmpmmSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 480) :=
    S.run_area hsigns h38 areaRootpmmpmmmpmmSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 492) :=
    S.run_area hsigns h39 areaRootpmmpmmmpmmSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 504) :=
    S.run_area hsigns h40 areaRootpmmpmmmpmmSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 516) :=
    S.run_area hsigns h41 areaRootpmmpmmmpmmSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 528) :=
    S.run_area hsigns h42 areaRootpmmpmmmpmmSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 540) :=
    S.run_area hsigns h43 areaRootpmmpmmmpmmSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 552) :=
    S.run_area hsigns h44 areaRootpmmpmmmpmmSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 564) :=
    S.run_area hsigns h45 areaRootpmmpmmmpmmSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 576) :=
    S.run_area hsigns h46 areaRootpmmpmmmpmmSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 588) :=
    S.run_area hsigns h47 areaRootpmmpmmmpmmSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 600) :=
    S.run_area hsigns h48 areaRootpmmpmmmpmmSlice49
  have h50 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 612) :=
    S.run_area hsigns h49 areaRootpmmpmmmpmmSlice50
  have h51 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 624) :=
    S.run_area hsigns h50 areaRootpmmpmmmpmmSlice51
  have h52 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 636) :=
    S.run_area hsigns h51 areaRootpmmpmmmpmmSlice52
  have h53 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 648) :=
    S.run_area hsigns h52 areaRootpmmpmmmpmmSlice53
  have h54 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 660) :=
    S.run_area hsigns h53 areaRootpmmpmmmpmmSlice54
  have h55 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 672) :=
    S.run_area hsigns h54 areaRootpmmpmmmpmmSlice55
  have h56 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 684) :=
    S.run_area hsigns h55 areaRootpmmpmmmpmmSlice56
  have h57 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 696) :=
    S.run_area hsigns h56 areaRootpmmpmmmpmmSlice57
  have h58 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 708) :=
    S.run_area hsigns h57 areaRootpmmpmmmpmmSlice58
  have h59 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 720) :=
    S.run_area hsigns h58 areaRootpmmpmmmpmmSlice59
  have h60 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 732) :=
    S.run_area hsigns h59 areaRootpmmpmmmpmmSlice60
  have h61 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 744) :=
    S.run_area hsigns h60 areaRootpmmpmmmpmmSlice61
  have h62 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 756) :=
    S.run_area hsigns h61 areaRootpmmpmmmpmmSlice62
  have h63 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 768) :=
    S.run_area hsigns h62 areaRootpmmpmmmpmmSlice63
  have h64 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 780) :=
    S.run_area hsigns h63 areaRootpmmpmmmpmmSlice64
  have h65 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 792) :=
    S.run_area hsigns h64 areaRootpmmpmmmpmmSlice65
  have h66 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 804) :=
    S.run_area hsigns h65 areaRootpmmpmmmpmmSlice66
  have h67 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 816) :=
    S.run_area hsigns h66 areaRootpmmpmmmpmmSlice67
  have h68 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 828) :=
    S.run_area hsigns h67 areaRootpmmpmmmpmmSlice68
  have h69 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 840) :=
    S.run_area hsigns h68 areaRootpmmpmmmpmmSlice69
  have h70 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 852) :=
    S.run_area hsigns h69 areaRootpmmpmmmpmmSlice70
  have h71 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 864) :=
    S.run_area hsigns h70 areaRootpmmpmmmpmmSlice71
  have h72 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmm stepsRootpmmpmmmpmm 873) :=
    S.run_area hsigns h71 areaRootpmmpmmmpmmSlice72
  exact h72

def factorsRootpmmpmmmpmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,3),6,0,3,true⟩,60,944,14,929,0,6,0⟩,[((-93/1000),[1,2]),((773694375201/1000000000000),[2,6]),((-773694375201/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,5,3),6,0,1,false⟩,64,47,14,917,0,57,56⟩,[((736875762897953/12500000000000000),[]),((36813/200000),[0]),((93/1000),[0,4]),((-437071980349/1000000000000),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(0,5,3),6,0,2,true⟩,64,47,14,917,0,928,60⟩,[((51842923795225239925149/1000000000000000000000000),[]),((36813/200000),[1,2]),((93/1000),[1,5]),((-437071980349/1000000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(0,5,3),6,1,3,true⟩,64,47,14,917,925,933,0⟩,[((251071980349/1000000000000),[0]),((93/1000),[0,4]),((-437071980349/1000000000000),[0,6]),((-93/1000),[2,4]),((437071980349/1000000000000),[2,6]),((93/1000),[5]),((-437071980349/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,5,3),6,2,3,false⟩,64,47,14,917,6,913,0⟩,[((251071980349/1000000000000),[1,2]),((93/1000),[1,5]),((-437071980349/1000000000000),[1,7]),((93/1000),[2,4]),((-437071980349/1000000000000),[2,6]),((-93/1000),[5]),((437071980349/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,5,3),6,3,5,true⟩,64,47,14,917,930,0,0⟩,[((344071980349/1000000000000),[2,4]),((-437071980349/1000000000000),[2,6]),((-437071980349/1000000000000),[4,7]),((-344071980349/1000000000000),[5]),((437071980349/1000000000000),[5,6]),((437071980349/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,5,3),6,3,8,true⟩,64,47,14,917,88,941,0⟩,[((93/1000),[2,4]),((-437071980349/1000000000000),[2,6]),((251071980349/1000000000000),[2,10]),((-93/1000),[4,11]),((-93/1000),[5]),((93/1000),[5,10]),((437071980349/1000000000000),[6,11]),((437071980349/1000000000000),[7]),((-437071980349/1000000000000),[7,10]),((-251071980349/1000000000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(1,5,3),6,3,5,true⟩,942,47,920,921,933,0,0⟩,[((-93/1000),[0]),((93/1000),[0,4]),((10579/15625),[2,4]),((-96257/125000),[2,6]),((-96257/125000),[4,7]),((-10579/15625),[5]),((96257/125000),[5,6]),((96257/125000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,0,1,true⟩,946,922,26,31,0,906,926⟩,[((-93/1000),[0,3]),((-93/1000),[0,6]),((521781/1000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,5,9),7,5,9,false⟩,73,53,34,940,903,0,0⟩,[((93/1000),[0,4]),((-93/1000),[0,12]),((-96703136503/200000000000),[4,9]),((78103136503/200000000000),[4,13]),((96703136503/200000000000),[5,8]),((-78103136503/200000000000),[5,12]),((-96703136503/200000000000),[8,13]),((96703136503/200000000000),[9,12])]⟩,
   ⟨.endpoint (2,3,4) true 938,[((-256717/500000),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (0,2,5) true 928,[((106331/500000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 943,[((122423/250000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (0,1,6) false 103,[((77609/125000),[]),((-1),[0,6])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 36,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 935,[((-15991/31250),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 944,[((-46039/250000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,6,9) true 42,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 46,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,5,6) false 47,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (4,7,9) false 50,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,7) true 918,[((-180749/1000000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,8) true 910,[((-60537/250000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 932,[((-395949/1000000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,9) true 936,[((-157637/1000000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,4,9) true 28,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 34,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,9) true 903,[((-40927/125000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,6,7) true 31,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 32,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,3) true 6,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 947,[((-516539/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 10,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,6) true 929,[((-74013/200000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 88,[((-367/1000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 930,[((-74013/200000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) false 14,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,2) false 93,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,7) false 945,[((-6999/40000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 927,[((-42067/200000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 939,[((-102111/250000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,6,9) true 923,[((-236189/500000),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (5,7,9) false 53,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),65,6⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),156,909⟩,[((-70300685643/500000000000),[]),((-26633/200000),[0,1]),((-106713/1000000),[0,6]),((119939/500000),[0,12]),((586137/1000000),[1,7]),((-113243/250000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),932,105⟩,[((-133796314437/1000000000000),[]),((-10253/250000),[0,1]),((-296901/1000000),[0,6]),((337913/1000000),[0,12]),((395949/1000000),[1,7]),((-354937/1000000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (6,4,9,1) [7] true (.opposite [7] [] (149/20)),(1,4,6),(4,6,9),(1,6,9),false,false,true,(13857/20000),946,912⟩,[((-69182421009/1000000000000),[]),((-560261/1000000),[0,3]),((-132589/1000000),[0,6]),((13857/20000),[0,12]),((481/12500),[3,7]),((521781/1000000),[3,13]),((-481/12500),[6]),((171069/1000000),[6,13]),((-171069/1000000),[7,12]),((-521781/1000000),[12])]⟩]

def polynomialsRootpmmpmmmpmm : List Polynomial := factorsRootpmmpmmmpmm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmm) : ∀ p ∈ polynomialsRootpmmpmmmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmpmm_sound S hp) (signsRootpmmpmmmpmm_sound S hp) (recordsRootpmmpmmmpmm_sound S hp)
  decide +kernel

def midRootpmmpmmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(111729/250000)),((94327/200000),(52751/62500)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmpmm : Box := [((834243/1000000),(84593/100000)),((410199/500000),(848209/1000000)),((834243/1000000),(167813/200000)),((206941/250000),(848209/1000000)),((108169/200000),(617011/1000000)),((105749/1000000),(43189/250000)),((665097/1000000),(706533/1000000)),((85387/200000),(522983/1000000)),((2447/10000),(207657/500000)),((343367/500000),(49589/62500)),((985057/1000000),1),((109967/1000000),(328119/1000000)),((38261/125000),(160929/500000)),((60131/62500),(244829/250000))]

def cutsRootpmmpmmmpmm : List Cut := [
   ⟨32,1,true,(197213/250000)⟩,
   ⟨32,2,true,(789139/1000000)⟩,
   ⟨39,0,true,(789139/1000000)⟩,
   ⟨36,11,false,(512759/1000000)⟩,
   ⟨41,12,true,(119541/500000)⟩,
   ⟨16,10,true,(919943/1000000)⟩,
   ⟨16,11,false,(43931/100000)⟩,
   ⟨10,3,true,(103909/250000)⟩,
   ⟨17,12,false,(447209/1000000)⟩,
   ⟨25,12,true,(133379/500000)⟩,
   ⟨25,13,true,(419039/500000)⟩,
   ⟨26,13,true,(118347/125000)⟩,
   ⟨27,0,false,(848209/1000000)⟩,
   ⟨27,3,true,(353903/500000)⟩,
   ⟨27,12,false,(54799/125000)⟩,
   ⟨27,13,true,(958847/1000000)⟩,
   ⟨11,5,false,(53917/200000)⟩,
   ⟨29,12,true,(11549/40000)⟩,
   ⟨42,4,true,(7524/15625)⟩,
   ⟨35,7,true,(105199/250000)⟩,
   ⟨12,7,false,(310383/500000)⟩,
   ⟨31,6,true,(27867/50000)⟩,
   ⟨31,7,false,(565071/1000000)⟩,
   ⟨13,6,false,(196693/250000)⟩,
   ⟨18,6,false,(747551/1000000)⟩,
   ⟨33,9,true,(11747/20000)⟩,
   ⟨22,9,false,(210641/250000)⟩,
   ⟨28,9,false,(49589/62500)⟩,
   ⟨40,8,true,(206287/1000000)⟩,
   ⟨23,8,true,(22427/100000)⟩,
   ⟨19,6,true,(295553/500000)⟩,
   ⟨37,4,true,(108169/200000)⟩,
   ⟨37,5,false,(43189/250000)⟩,
   ⟨44,8,false,(208409/500000)⟩,
   ⟨30,8,true,(48757/200000)⟩,
   ⟨30,9,true,(343367/500000)⟩,
   ⟨21,6,false,(738341/1000000)⟩,
   ⟨38,7,false,(556563/1000000)⟩,
   ⟨43,6,true,(37117/62500)⟩,
   ⟨46,2,false,(848209/1000000)⟩,
   ⟨45,1,false,(848209/1000000)⟩,
   ⟨48,1,true,(102469/125000)⟩,
   ⟨48,2,true,(834243/1000000)⟩,
   ⟨48,10,true,(985057/1000000)⟩,
   ⟨48,11,true,(10961/100000)⟩,
   ⟨49,6,true,(159097/250000)⟩,
   ⟨50,6,true,(665097/1000000)⟩,
   ⟨47,7,false,(276997/500000)⟩,
   ⟨51,0,false,(84593/100000)⟩,
   ⟨51,13,true,(60131/62500)⟩,
   ⟨14,0,true,(834243/1000000)⟩,
   ⟨14,2,false,(84593/100000)⟩,
   ⟨15,3,false,(848209/1000000)⟩,
   ⟨0,7,false,(541231/1000000)⟩,
   ⟨1,6,false,(714093/1000000)⟩,
   ⟨2,7,false,(537703/1000000)⟩,
   ⟨3,7,false,(522983/1000000)⟩,
   ⟨4,6,false,(355161/500000)⟩,
   ⟨5,7,true,(212219/500000)⟩,
   ⟨6,6,false,(706533/1000000)⟩,
   ⟨7,7,true,(85387/200000)⟩,
   ⟨8,8,true,(2447/10000)⟩,
   ⟨9,8,false,(207657/500000)⟩,
   ⟨34,11,true,(54821/500000)⟩,
   ⟨32,1,true,(410199/500000)⟩,
   ⟨16,11,false,(328119/1000000)⟩,
   ⟨24,11,true,(109967/1000000)⟩,
   ⟨17,12,false,(427801/1000000)⟩,
   ⟨25,12,true,(38261/125000)⟩,
   ⟨20,2,false,(167813/200000)⟩,
   ⟨20,3,true,(206941/250000)⟩,
   ⟨20,12,false,(160929/500000)⟩,
   ⟨20,13,false,(244829/250000)⟩]

theorem midRootpmmpmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmm) : midRootpmmpmmmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmm) : boxRootpmmpmmmpmm.Holds x := by
  have hb := midRootpmmpmmmpmm_sound S hp
  have hf := factorsRootpmmpmmmpmm_sound S hp
  have b0 : Box.Holds [((789139/1000000),(848209/1000000)),((197213/250000),(879439/1000000)),((789139/1000000),(879759/1000000)),((353903/500000),(10993/12500)),((108169/200000),(617011/1000000)),((105749/1000000),(53917/200000)),((295553/500000),(747551/1000000)),((105199/250000),(565071/1000000)),((22427/100000),(111729/250000)),((11747/20000),(49589/62500)),((919943/1000000),1),((105749/1000000),(43931/100000)),((11549/40000),(54799/125000)),((958847/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((834243/1000000),(84593/100000)),((102469/125000),(848209/1000000)),((834243/1000000),(84593/100000)),((353903/500000),(848209/1000000)),((108169/200000),(617011/1000000)),((105749/1000000),(43189/250000)),((665097/1000000),(706533/1000000)),((85387/200000),(522983/1000000)),((2447/10000),(207657/500000)),((343367/500000),(49589/62500)),((985057/1000000),1),((54821/500000),(43931/100000)),((11549/40000),(54799/125000)),((60131/62500),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmmmpmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((834243/1000000),(84593/100000)),((410199/500000),(848209/1000000)),((834243/1000000),(167813/200000)),((206941/250000),(848209/1000000)),((108169/200000),(617011/1000000)),((105749/1000000),(43189/250000)),((665097/1000000),(706533/1000000)),((85387/200000),(522983/1000000)),((2447/10000),(207657/500000)),((343367/500000),(49589/62500)),((985057/1000000),1),((109967/1000000),(328119/1000000)),((38261/125000),(160929/500000)),((60131/62500),(244829/250000))] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmmmpmm.drop 64).take 9) (by decide +kernel)
  exact b2

theorem terminalRootpmmpmmmpmm_checked : emptyBox polynomialsRootpmmpmmmpmm[26]! boxRootpmmpmmmpmm = true := by decide +kernel

theorem caseRootpmmpmmmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmm) : False :=
  by
  apply emptyBox_sound terminalRootpmmpmmmpmm_checked (boxRootpmmpmmmpmm_sound S hp)
  apply factorsRootpmmpmmmpmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmpmmmpmm) (n := 26) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
