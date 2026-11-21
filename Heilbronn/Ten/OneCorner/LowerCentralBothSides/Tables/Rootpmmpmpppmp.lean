module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks2
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks3
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks4
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks5
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks6
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks7
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks8
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks9
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks10
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks11
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks12
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks13
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks14
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks15
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks16
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks17
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks18
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks19
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks20
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppmp.Checks21

/-! Exact signed and affine deductions for rootpmmpmpppmp. -/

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

theorem recordsRootpmmpmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmp) : RecordsHold A recordsRootpmmpmpppmp := by
  have hsigns := signsRootpmmpmpppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpppmp_sound S hp) (ancestorsRootpmmpmpppmp_sound S hp) seedsRootpmmpmpppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 12) :=
    S.run_area hsigns hbase areaRootpmmpmpppmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 24) :=
    S.run_area hsigns h0 areaRootpmmpmpppmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 36) :=
    S.run_area hsigns h1 areaRootpmmpmpppmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 48) :=
    S.run_area hsigns h2 areaRootpmmpmpppmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 60) :=
    S.run_area hsigns h3 areaRootpmmpmpppmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 72) :=
    S.run_area hsigns h4 areaRootpmmpmpppmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 84) :=
    S.run_area hsigns h5 areaRootpmmpmpppmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 96) :=
    S.run_area hsigns h6 areaRootpmmpmpppmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 108) :=
    S.run_area hsigns h7 areaRootpmmpmpppmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 120) :=
    S.run_area hsigns h8 areaRootpmmpmpppmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 132) :=
    S.run_area hsigns h9 areaRootpmmpmpppmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 144) :=
    S.run_area hsigns h10 areaRootpmmpmpppmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 156) :=
    S.run_area hsigns h11 areaRootpmmpmpppmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 168) :=
    S.run_area hsigns h12 areaRootpmmpmpppmpSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 180) :=
    S.run_area hsigns h13 areaRootpmmpmpppmpSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 192) :=
    S.run_area hsigns h14 areaRootpmmpmpppmpSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 204) :=
    S.run_area hsigns h15 areaRootpmmpmpppmpSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 216) :=
    S.run_area hsigns h16 areaRootpmmpmpppmpSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 228) :=
    S.run_area hsigns h17 areaRootpmmpmpppmpSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 240) :=
    S.run_area hsigns h18 areaRootpmmpmpppmpSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 252) :=
    S.run_area hsigns h19 areaRootpmmpmpppmpSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 264) :=
    S.run_area hsigns h20 areaRootpmmpmpppmpSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 276) :=
    S.run_area hsigns h21 areaRootpmmpmpppmpSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 288) :=
    S.run_area hsigns h22 areaRootpmmpmpppmpSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 300) :=
    S.run_area hsigns h23 areaRootpmmpmpppmpSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 312) :=
    S.run_area hsigns h24 areaRootpmmpmpppmpSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 324) :=
    S.run_area hsigns h25 areaRootpmmpmpppmpSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 336) :=
    S.run_area hsigns h26 areaRootpmmpmpppmpSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 348) :=
    S.run_area hsigns h27 areaRootpmmpmpppmpSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 360) :=
    S.run_area hsigns h28 areaRootpmmpmpppmpSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 372) :=
    S.run_area hsigns h29 areaRootpmmpmpppmpSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 384) :=
    S.run_area hsigns h30 areaRootpmmpmpppmpSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 396) :=
    S.run_area hsigns h31 areaRootpmmpmpppmpSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 408) :=
    S.run_area hsigns h32 areaRootpmmpmpppmpSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 420) :=
    S.run_area hsigns h33 areaRootpmmpmpppmpSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 432) :=
    S.run_area hsigns h34 areaRootpmmpmpppmpSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 444) :=
    S.run_area hsigns h35 areaRootpmmpmpppmpSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 456) :=
    S.run_area hsigns h36 areaRootpmmpmpppmpSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 468) :=
    S.run_area hsigns h37 areaRootpmmpmpppmpSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 480) :=
    S.run_area hsigns h38 areaRootpmmpmpppmpSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 492) :=
    S.run_area hsigns h39 areaRootpmmpmpppmpSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 504) :=
    S.run_area hsigns h40 areaRootpmmpmpppmpSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 516) :=
    S.run_area hsigns h41 areaRootpmmpmpppmpSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 528) :=
    S.run_area hsigns h42 areaRootpmmpmpppmpSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 540) :=
    S.run_area hsigns h43 areaRootpmmpmpppmpSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 552) :=
    S.run_area hsigns h44 areaRootpmmpmpppmpSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 564) :=
    S.run_area hsigns h45 areaRootpmmpmpppmpSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 576) :=
    S.run_area hsigns h46 areaRootpmmpmpppmpSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 588) :=
    S.run_area hsigns h47 areaRootpmmpmpppmpSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 600) :=
    S.run_area hsigns h48 areaRootpmmpmpppmpSlice49
  have h50 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 612) :=
    S.run_area hsigns h49 areaRootpmmpmpppmpSlice50
  have h51 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 624) :=
    S.run_area hsigns h50 areaRootpmmpmpppmpSlice51
  have h52 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 636) :=
    S.run_area hsigns h51 areaRootpmmpmpppmpSlice52
  have h53 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 648) :=
    S.run_area hsigns h52 areaRootpmmpmpppmpSlice53
  have h54 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 660) :=
    S.run_area hsigns h53 areaRootpmmpmpppmpSlice54
  have h55 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 672) :=
    S.run_area hsigns h54 areaRootpmmpmpppmpSlice55
  have h56 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 684) :=
    S.run_area hsigns h55 areaRootpmmpmpppmpSlice56
  have h57 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 696) :=
    S.run_area hsigns h56 areaRootpmmpmpppmpSlice57
  have h58 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 708) :=
    S.run_area hsigns h57 areaRootpmmpmpppmpSlice58
  have h59 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 720) :=
    S.run_area hsigns h58 areaRootpmmpmpppmpSlice59
  have h60 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 732) :=
    S.run_area hsigns h59 areaRootpmmpmpppmpSlice60
  have h61 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 744) :=
    S.run_area hsigns h60 areaRootpmmpmpppmpSlice61
  have h62 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 756) :=
    S.run_area hsigns h61 areaRootpmmpmpppmpSlice62
  have h63 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 768) :=
    S.run_area hsigns h62 areaRootpmmpmpppmpSlice63
  have h64 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 780) :=
    S.run_area hsigns h63 areaRootpmmpmpppmpSlice64
  have h65 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 792) :=
    S.run_area hsigns h64 areaRootpmmpmpppmpSlice65
  have h66 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 804) :=
    S.run_area hsigns h65 areaRootpmmpmpppmpSlice66
  have h67 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 816) :=
    S.run_area hsigns h66 areaRootpmmpmpppmpSlice67
  have h68 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 828) :=
    S.run_area hsigns h67 areaRootpmmpmpppmpSlice68
  have h69 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 840) :=
    S.run_area hsigns h68 areaRootpmmpmpppmpSlice69
  have h70 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 852) :=
    S.run_area hsigns h69 areaRootpmmpmpppmpSlice70
  have h71 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 864) :=
    S.run_area hsigns h70 areaRootpmmpmpppmpSlice71
  have h72 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 876) :=
    S.run_area hsigns h71 areaRootpmmpmpppmpSlice72
  have h73 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 888) :=
    S.run_area hsigns h72 areaRootpmmpmpppmpSlice73
  have h74 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 900) :=
    S.run_area hsigns h73 areaRootpmmpmpppmpSlice74
  have h75 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 912) :=
    S.run_area hsigns h74 areaRootpmmpmpppmpSlice75
  have h76 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 924) :=
    S.run_area hsigns h75 areaRootpmmpmpppmpSlice76
  have h77 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 936) :=
    S.run_area hsigns h76 areaRootpmmpmpppmpSlice77
  have h78 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 948) :=
    S.run_area hsigns h77 areaRootpmmpmpppmpSlice78
  have h79 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 960) :=
    S.run_area hsigns h78 areaRootpmmpmpppmpSlice79
  have h80 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 972) :=
    S.run_area hsigns h79 areaRootpmmpmpppmpSlice80
  have h81 : RecordsHold A (recordsThrough seedsRootpmmpmpppmp stepsRootpmmpmpppmp 982) :=
    S.run_area hsigns h80 areaRootpmmpmpppmpSlice81
  exact h81

def factorsRootpmmpmpppmp : List PhysicalFactor := [
   ⟨.quadArea (6,1,0,5) false (.original (.scalar 1022)) [7] 1024 1033 14 2,[((-7290438423/500000000000),[]),((-76119/1000000),[0,4]),((76119/1000000),[0,6]),((599371/1000000),[4,7]),((-599371/1000000),[5,6])]⟩,
   ⟨.quadArea (1,0,6,9) false (.original (.scalar 1022)) [7] 1024 4 1055 1027,[((-10003359/250000000),[]),((-559507/1000000),[0,6]),((599371/1000000),[0,12]),((559507/1000000),[6,13]),((-559507/1000000),[7,12])]⟩,
   ⟨.quadArea (6,9,1,5) false (.original (.scalar 1052)) [7] 1055 1040 1033 1046,[((-8791485633/200000000000),[]),((-48407/100000),[0,4]),((48407/100000),[0,6]),((3217/10000),[4,7]),((16237/100000),[4,13]),((-3217/10000),[5,6]),((-16237/100000),[5,12]),((-16237/100000),[6,13]),((16237/100000),[7,12])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),6,0,1,false⟩,56,1057,1024,11,0,56,0⟩,[((929763359/6250000000),[]),((107563/250000),[0]),((-10997/12500),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),7,0,1,false⟩,56,1019,1058,1025,0,56,0⟩,[((445785389/3125000000),[]),((187351/1000000),[0]),((-10997/12500),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,1022,29,1058,1012,1024,0,0⟩,[((506371/1000000),[0,6]),((-599371/1000000),[0,8]),((-599371/1000000),[6,9]),((599371/1000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),5,3,8,true⟩,63,1036,1045,7,1009,35,1039⟩,[((-22417743/1000000000),[]),((175049/1000000),[1,2]),((-175049/1000000),[1,11]),((-879439/1000000),[2,4]),((241051/1000000),[2,10]),((93/1000),[2,12]),((879439/1000000),[4,11]),((879439/1000000),[5]),((-879439/1000000),[5,10]),((93/1000),[10,13]),((-241051/1000000),[11]),((-93/1000),[11,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),6,1,3,true⟩,1053,50,1012,11,1023,0,1019⟩,[((59577/200000),[0]),((-96777/200000),[0,6]),((93/1000),[0,8]),((96777/200000),[2,6]),((-93/1000),[2,8]),((-96777/200000),[7]),((93/1000),[9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,1,true⟩,65,1035,1019,17,0,0,1023⟩,[((-93/1000),[0]),((-194313/1000000),[0,1]),((439879653/500000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,66,36,1054,1029,0,0,6⟩,[((-93/1000),[0,1]),((-66711/200000),[1]),((10992998497/12500000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,3,7,false⟩,122,50,1017,1041,1035,0,0⟩,[((-93/1000),[1,2]),((93/1000),[1,9]),((587821/1000000),[2,6]),((-494821/1000000),[2,8]),((-587821/1000000),[6,9]),((-587821/1000000),[7]),((587821/1000000),[7,8]),((494821/1000000),[9])]⟩,
   ⟨.endpoint (2,3,7) true 122,[((587821/1000000),[]),((-1),[1,2]),(1,[1,9]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (2,4,6) true 1056,[((3901/12500),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (2,6,7) true 1049,[((290239/1000000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (3,5,7) false 1038,[((220491/500000),[]),((-1),[2,4]),(1,[2,8]),(1,[4,9]),(1,[5]),((-1),[5,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,5) false 68,[((774010774087/1000000000000),[]),((-1),[0]),(1,[0,4]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,7) false 1043,[((349499/1000000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,6,7) true 1003,[((148971/500000),[]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,3,8) false 35,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,5) true 1047,[((-10231/31250),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,5,9) false 1036,[((-370339/1000000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (3,4,9) true 46,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 44,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 1007,[((-78639/250000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,7) false 1037,[((-314549/1000000),[]),(1,[2,4]),((-1),[2,8]),((-1),[4,9]),((-1),[5]),(1,[5,8]),(1,[9])]⟩,
   ⟨.endpoint (3,5,9) false 49,[((-347/500),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) false 1042,[((-23293/250000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,7) false 50,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (1,2,4) true 16,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,7) true 17,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,8) true 1030,[((-210577/500000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 19,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,7) false 1019,[((-194313/1000000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,5) false 21,[((-347/500),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 1057,[((-93707/500000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 26,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 32,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 33,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,6) true 1033,[((-70963/200000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 29,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,7) true 1059,[((-373033/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,7) true 1025,[((-83987/250000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,9) true 1026,[((-91937/125000),[]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (0,3,5) false 10,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) true 11,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,3) false 1023,[((-179333/250000),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,6) false 1024,[((-107563/250000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,7,9) true 1021,[((-148263/1000000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,6) true 14,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 1012,[((-37487/250000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,7,9) true 53,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,9) true 1040,[((-340083/1000000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (6,7,8) true 54,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,7,9) false 1020,[((-7419/62500),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,5,2,4) [6,7] false) true,[((-93/125),[]),(1,[0,3]),((-1),[0,4]),(1,[1]),((-1),[1,5])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.spread (0,2,6,1) 5 7 0 6 true (1457/250),[((-135501/250000),[]),(1,[0,6]),(1,[1,7]),((-1),[4,7]),(1,[5,6]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.spread (0,2,3,7) 5 6 2 7 false (1457/250),[((-135501/250000),[]),(1,[1,2]),(1,[1,5]),((-1),[1,7]),((-1),[2,8]),(1,[4,9]),((-1),[5,8]),((-1),[6,9]),(1,[7,8]),(1,[9])]⟩,
   ⟨.quadSupport (5,2,6,1) false (.original (.scalar 1002)) [7] (.opposite [7] [7] 12),[((-142359/200000),[0,1]),((-80841/200000),[0,4]),((279/250),[0,6]),((142359/200000),[1,5]),((279/250),[4,7]),((-279/250),[5,6])]⟩,
   ⟨.quadSupport (3,1,7,8) false (.original (.scalar 1060)) [6] (.opposite [6] [] (149/20)),[((-73739/200000),[0]),((73739/200000),[0,10]),((-13857/20000),[2,8]),((64831/200000),[2,10]),((13857/20000),[8,11]),((13857/20000),[9]),((-13857/20000),[9,10]),((-64831/200000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,8,6) [7] true (.standard 0),(1,2,6),(1,2,8),(1,6,8),true,true,false,(2697/5000),1048,1030⟩,[((-103353929101/500000000000),[]),((-372567/1000000),[0,1]),((210577/500000),[0,6]),((-48587/1000000),[0,10]),((-59123/500000),[1,7]),((490813/1000000),[1,11]),((-2697/5000),[6,11]),((2697/5000),[7,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,3,9,1) [6,7] true (.standard 2),(1,3,5),(3,5,9),(1,5,9),false,false,true,(897/1000),68,49⟩,[((-268581738608189/500000000000000),[]),((-203/1000),[0]),((-347/500),[0,4]),((897/1000),[0,12]),((571010774087/1000000000000),[2,4]),((-774010774087/1000000000000),[2,12]),((122989225913/1000000000000),[4,13]),((-571010774087/1000000000000),[5]),((-122989225913/1000000000000),[5,12]),((774010774087/1000000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,3,9,1) [6,7] true (.standard 2),(1,3,5),(3,5,9),(1,5,9),false,false,true,(897/1000),21,75⟩,[((-272487440059849/500000000000000),[]),((-111733602133/1000000000000),[0]),((-785266397867/1000000000000),[0,4]),((897/1000),[0,12]),((582266397867/1000000000000),[2,4]),((-347/500),[2,12]),((203/1000),[4,13]),((-582266397867/1000000000000),[5]),((-203/1000),[5,12]),((347/500),[13])]⟩]

def polynomialsRootpmmpmpppmp : List Polynomial := factorsRootpmmpmpppmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmp) : ∀ p ∈ polynomialsRootpmmpmpppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpppmp_sound S hp) (signsRootpmmpmpppmp_sound S hp) (recordsRootpmmpmpppmp_sound S hp)
  decide +kernel

def midRootpmmpmpppmp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((229101/500000),(19661/25000)),((196371/500000),(87333/125000)),((31567/125000),(576561/1000000)),((33217/100000),(21293/31250)),((209123/250000),1),((105749/1000000),(462437/1000000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootpmmpmpppmp : Box := [((374519/500000),(219089/250000)),((347/500),(429109/500000)),((640847/1000000),(219089/250000)),((638979/1000000),(429109/500000)),((114883/500000),(104691/250000)),((108357/1000000),(45589/250000)),((33333/62500),(142961/200000)),((483637/1000000),(669701/1000000)),((129497/500000),(53679/125000)),((501923/1000000),(166377/250000)),((438543/500000),1),((44089/200000),(225929/500000)),((53057/500000),(110183/500000)),((461119/500000),1)]

def cutsRootpmmpmpppmp : List Cut := [
   ⟨43,12,false,(43213/100000)⟩,
   ⟨46,0,true,(179333/250000)⟩,
   ⟨30,11,true,(3421/15625)⟩,
   ⟨28,3,true,(310463/500000)⟩,
   ⟨35,13,true,(428529/500000)⟩,
   ⟨48,6,true,(15283/31250)⟩,
   ⟨40,9,true,(424171/1000000)⟩,
   ⟨23,2,true,(314063/500000)⟩,
   ⟨23,8,false,(130997/250000)⟩,
   ⟨23,11,false,(458929/1000000)⟩,
   ⟨16,8,false,(487221/1000000)⟩,
   ⟨34,7,false,(346173/500000)⟩,
   ⟨36,9,false,(340243/500000)⟩,
   ⟨45,7,true,(100047/250000)⟩,
   ⟨33,5,false,(1161/6250)⟩,
   ⟨38,6,true,(513111/1000000)⟩,
   ⟨19,4,false,(34503/62500)⟩,
   ⟨25,12,false,(27953/125000)⟩,
   ⟨25,13,true,(441049/500000)⟩,
   ⟨53,6,true,(527363/1000000)⟩,
   ⟨20,4,false,(439749/1000000)⟩,
   ⟨42,9,true,(123643/250000)⟩,
   ⟨24,8,false,(475441/1000000)⟩,
   ⟨54,7,true,(401827/1000000)⟩,
   ⟨65,7,true,(55713/125000)⟩,
   ⟨66,13,true,(225371/250000)⟩,
   ⟨67,13,true,(902103/1000000)⟩,
   ⟨64,8,false,(472583/1000000)⟩,
   ⟨3,6,false,(724783/1000000)⟩,
   ⟨4,8,false,(439001/1000000)⟩,
   ⟨5,9,false,(338977/500000)⟩,
   ⟨6,4,false,(434219/1000000)⟩,
   ⟨7,7,false,(340869/500000)⟩,
   ⟨8,8,true,(129497/500000)⟩,
   ⟨9,7,true,(227569/500000)⟩,
   ⟨10,7,false,(169701/250000)⟩,
   ⟨18,1,false,(171853/200000)⟩,
   ⟨18,10,true,(109483/125000)⟩,
   ⟨28,3,true,(157219/250000)⟩,
   ⟨41,5,true,(13529/125000)⟩,
   ⟨23,2,true,(636497/1000000)⟩,
   ⟨23,11,false,(455261/1000000)⟩,
   ⟨44,4,true,(45747/200000)⟩,
   ⟨36,9,false,(338409/500000)⟩,
   ⟨33,0,true,(185683/250000)⟩,
   ⟨25,12,false,(110343/500000)⟩,
   ⟨53,6,true,(531379/1000000)⟩,
   ⟨20,4,false,(104953/250000)⟩,
   ⟨42,9,true,(125199/250000)⟩,
   ⟨56,3,false,(171853/200000)⟩,
   ⟨65,7,true,(479163/1000000)⟩,
   ⟨66,13,true,(459159/500000)⟩,
   ⟨3,6,false,(716721/1000000)⟩,
   ⟨4,8,false,(43127/100000)⟩,
   ⟨5,9,false,(670637/1000000)⟩,
   ⟨7,7,false,(677517/1000000)⟩,
   ⟨10,7,false,(674289/1000000)⟩,
   ⟨28,3,true,(127351/200000)⟩,
   ⟨35,0,false,(175317/200000)⟩,
   ⟨23,2,true,(63797/100000)⟩,
   ⟨33,0,true,(149227/200000)⟩,
   ⟨33,5,false,(91959/500000)⟩,
   ⟨53,6,true,(266001/500000)⟩,
   ⟨42,9,true,(250589/500000)⟩,
   ⟨58,2,false,(175317/200000)⟩,
   ⟨65,7,true,(96527/200000)⟩,
   ⟨66,13,true,(230143/250000)⟩,
   ⟨3,6,false,(715683/1000000)⟩,
   ⟨4,8,false,(17211/40000)⟩,
   ⟨5,9,false,(133473/200000)⟩,
   ⟨10,7,false,(671293/1000000)⟩,
   ⟨47,12,true,(106093/1000000)⟩,
   ⟨18,1,false,(429293/500000)⟩,
   ⟨18,10,true,(438261/500000)⟩,
   ⟨30,11,true,(27543/125000)⟩,
   ⟨28,3,true,(638001/1000000)⟩,
   ⟨35,0,false,(876523/1000000)⟩,
   ⟨41,5,true,(108317/1000000)⟩,
   ⟨23,2,true,(640339/1000000)⟩,
   ⟨23,11,false,(452087/1000000)⟩,
   ⟨44,4,true,(11483/50000)⟩,
   ⟨27,7,false,(134161/200000)⟩,
   ⟨33,0,true,(374289/500000)⟩,
   ⟨33,5,false,(3651/20000)⟩,
   ⟨25,12,false,(110209/500000)⟩,
   ⟨53,6,true,(266553/500000)⟩,
   ⟨20,4,false,(419123/1000000)⟩,
   ⟨42,9,true,(501791/1000000)⟩,
   ⟨58,2,false,(876523/1000000)⟩,
   ⟨56,3,false,(429293/500000)⟩,
   ⟨65,7,true,(1933/4000)⟩,
   ⟨66,13,true,(460957/500000)⟩,
   ⟨3,6,false,(11171/15625)⟩,
   ⟨4,8,false,(85913/200000)⟩,
   ⟨5,9,false,(665997/1000000)⟩,
   ⟨10,7,false,(134123/200000)⟩,
   ⟨18,1,false,(858271/1000000)⟩,
   ⟨18,10,true,(27407/31250)⟩,
   ⟨30,11,true,(220371/1000000)⟩,
   ⟨28,3,true,(319413/500000)⟩,
   ⟨35,0,false,(876411/1000000)⟩,
   ⟨41,5,true,(108357/1000000)⟩,
   ⟨23,2,true,(128133/200000)⟩,
   ⟨23,11,false,(18081/40000)⟩,
   ⟨44,4,true,(114861/500000)⟩,
   ⟨27,7,false,(41877/62500)⟩,
   ⟨33,0,true,(748843/1000000)⟩,
   ⟨33,5,false,(91229/500000)⟩,
   ⟨25,12,false,(110183/500000)⟩,
   ⟨53,6,true,(106651/200000)⟩,
   ⟨20,4,false,(418811/1000000)⟩,
   ⟨42,9,true,(125469/250000)⟩,
   ⟨58,2,false,(876411/1000000)⟩,
   ⟨56,3,false,(858271/1000000)⟩,
   ⟨65,7,true,(241787/500000)⟩,
   ⟨66,13,true,(922127/1000000)⟩,
   ⟨3,6,false,(44679/62500)⟩,
   ⟨4,8,false,(429489/1000000)⟩,
   ⟨5,9,false,(332827/500000)⟩,
   ⟨47,12,true,(53057/500000)⟩,
   ⟨18,1,false,(858241/1000000)⟩,
   ⟨18,10,true,(877057/1000000)⟩,
   ⟨30,11,true,(220421/1000000)⟩,
   ⟨28,3,true,(319457/500000)⟩,
   ⟨35,0,false,(219089/250000)⟩,
   ⟨23,2,true,(128159/200000)⟩,
   ⟨23,11,false,(451913/1000000)⟩,
   ⟨44,4,true,(229751/1000000)⟩,
   ⟨27,7,false,(41863/62500)⟩,
   ⟨33,0,true,(11703/15625)⟩,
   ⟨33,5,false,(9119/50000)⟩,
   ⟨53,6,true,(53331/100000)⟩,
   ⟨20,4,false,(13087/31250)⟩,
   ⟨42,9,true,(50191/100000)⟩,
   ⟨58,2,false,(219089/250000)⟩,
   ⟨56,3,false,(858241/1000000)⟩,
   ⟨65,7,true,(96723/200000)⟩,
   ⟨66,13,true,(922213/1000000)⟩,
   ⟨3,6,false,(714819/1000000)⟩,
   ⟨4,8,false,(214723/500000)⟩,
   ⟨5,9,false,(332771/500000)⟩,
   ⟨18,1,false,(429109/500000)⟩,
   ⟨18,10,true,(438543/500000)⟩,
   ⟨30,11,true,(44089/200000)⟩,
   ⟨28,3,true,(127793/200000)⟩,
   ⟨23,2,true,(640847/1000000)⟩,
   ⟨23,11,false,(225929/500000)⟩,
   ⟨44,4,true,(114883/500000)⟩,
   ⟨27,7,false,(334859/500000)⟩,
   ⟨33,0,true,(374519/500000)⟩,
   ⟨33,5,false,(45589/250000)⟩,
   ⟨53,6,true,(33333/62500)⟩,
   ⟨20,4,false,(104691/250000)⟩,
   ⟨42,9,true,(501923/1000000)⟩,
   ⟨56,3,false,(429109/500000)⟩,
   ⟨65,7,true,(483637/1000000)⟩,
   ⟨66,13,true,(461119/500000)⟩,
   ⟨3,6,false,(142961/200000)⟩,
   ⟨4,8,false,(53679/125000)⟩,
   ⟨5,9,false,(166377/250000)⟩,
   ⟨28,3,true,(638979/1000000)⟩,
   ⟨27,7,false,(669701/1000000)⟩]

theorem midRootpmmpmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmp) : midRootpmmpmpppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmp) : boxRootpmmpmpppmp.Holds x := by
  have hb := midRootpmmpmpppmp_sound S hp
  have hf := factorsRootpmmpmpppmp_sound S hp
  have b0 : Box.Holds [((179333/250000),(10997/12500)),((347/500),(879439/1000000)),((314063/500000),(879759/1000000)),((310463/500000),(10993/12500)),((225913/1000000),(434219/1000000)),((105749/1000000),(1161/6250)),((527363/1000000),(724783/1000000)),((55713/125000),(346173/500000)),((31567/125000),(439001/1000000)),((123643/250000),(338977/500000)),((209123/250000),1),((3421/15625),(458929/1000000)),((10571/100000),(27953/125000)),((902103/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpppmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((149227/200000),(175317/200000)),((347/500),(171853/200000)),((63797/100000),(879759/1000000)),((127351/200000),(171853/200000)),((45747/200000),(104953/250000)),((13529/125000),(91959/500000)),((266001/500000),(716721/1000000)),((479163/1000000),(674289/1000000)),((129497/500000),(43127/100000)),((250589/500000),(670637/1000000)),((109483/125000),1),((3421/15625),(455261/1000000)),((10571/100000),(110343/500000)),((459159/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmpppmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((374289/500000),(876523/1000000)),((347/500),(429293/500000)),((640339/1000000),(876523/1000000)),((638001/1000000),(429293/500000)),((11483/50000),(419123/1000000)),((108317/1000000),(3651/20000)),((266553/500000),(11171/15625)),((1933/4000),(134123/200000)),((129497/500000),(85913/200000)),((501791/1000000),(665997/1000000)),((438261/500000),1),((27543/125000),(452087/1000000)),((106093/1000000),(110209/500000)),((460957/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmpppmp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((748843/1000000),(219089/250000)),((347/500),(858241/1000000)),((128159/200000),(876411/1000000)),((319457/500000),(858271/1000000)),((229751/1000000),(418811/1000000)),((108357/1000000),(91229/500000)),((106651/200000),(44679/62500)),((241787/500000),(41877/62500)),((129497/500000),(429489/1000000)),((125469/250000),(332827/500000)),((877057/1000000),1),((220421/1000000),(451913/1000000)),((53057/500000),(110183/500000)),((922127/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmpmpppmp.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((374519/500000),(219089/250000)),((347/500),(429109/500000)),((640847/1000000),(219089/250000)),((127793/200000),(429109/500000)),((114883/500000),(104691/250000)),((108357/1000000),(45589/250000)),((33333/62500),(142961/200000)),((483637/1000000),(334859/500000)),((129497/500000),(53679/125000)),((501923/1000000),(166377/250000)),((438543/500000),1),((44089/200000),(225929/500000)),((53057/500000),(110183/500000)),((461119/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpmmpmpppmp.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((374519/500000),(219089/250000)),((347/500),(429109/500000)),((640847/1000000),(219089/250000)),((638979/1000000),(429109/500000)),((114883/500000),(104691/250000)),((108357/1000000),(45589/250000)),((33333/62500),(142961/200000)),((483637/1000000),(669701/1000000)),((129497/500000),(53679/125000)),((501923/1000000),(166377/250000)),((438543/500000),1),((44089/200000),(225929/500000)),((53057/500000),(110183/500000)),((461119/500000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootpmmpmpppmp.drop 160).take 2) (by decide +kernel)
  exact b5

def combinationRootpmmpmpppmp : Combination := ⟨[.coordinate 5 true,.coordinate 12 false,.coordinate 9 false,.coordinate 0 true,.coordinate 4 true,.coordinate 7 false,.coordinate 8 true,.coordinate 6 false,.coordinate 1 true,.coordinate 6 true,.coordinate 13 false,.physical 58,.coordinate 3 false,.coordinate 2 true,.coordinate 3 true,.coordinate 0 false,.coordinate 1 false,.coordinate 2 false,.physical 57,.coordinate 9 true,.coordinate 13 true,.coordinate 4 false,.coordinate 12 true,.coordinate 8 false,.coordinate 7 true,.physical 56,.coordinate 5 false,.physical 31,.physical 21,.physical 35,.physical 41,.physical 22,.physical 37,.physical 29,.physical 11,.physical 51,.physical 17,.physical 44,.physical 52,.physical 12,.physical 27,.physical 45,.physical 15,.physical 32,.physical 49,.physical 13,.physical 50,.physical 42,.physical 39,.physical 26,.physical 14,.physical 55,.physical 61,.physical 0,.physical 1,.physical 62,.physical 59,.physical 63,.physical 60,.physical 2],
   [(2,[0,1]),
    (1,[1,2]),
    (4,[3,4,5]),
    (20,[2,3,4]),
    (33,[0,1,3]),
    (49,[3,6,7]),
    (34,[1,2,3]),
    (2,[8,9,10]),
    (1,[6,8,11]),
    (5,[8,10,12]),
    (1,[1,2,8]),
    (3,[2,4,13]),
    (4,[0,1,13]),
    (1,[5,6,13]),
    (5,[1,2,13]),
    (9,[9,10,14]),
    (5,[1,2,14]),
    (14,[4,9,10]),
    (3,[2,4,6]),
    (17,[4,10,15]),
    (2,[4,10,16]),
    (3,[4,10,17]),
    (1,[4,10,12]),
    (1,[4,5,7]),
    (3,[2,4,7]),
    (1,[2,4,10]),
    (19,[2,4,18]),
    (1,[0,9,12]),
    (1,[0,7,9]),
    (1,[0,6,16]),
    (14,[0,6,7]),
    (1,[0,1,19]),
    (1,[0,1,20]),
    (6,[0,16,21]),
    (3,[0,16,18]),
    (14,[0,1,7]),
    (2,[0,1,5]),
    (5,[0,1,18]),
    (1,[9,17,19]),
    (7,[9,11,22]),
    (3,[9,15,16]),
    (23,[9,12,15]),
    (11,[9,15,21]),
    (2,[9,12,17]),
    (32,[9,10,23]),
    (8,[2,9,10]),
    (2,[15,16,24]),
    (1,[12,16,24]),
    (1,[6,6,10]),
    (4,[2,6,15]),
    (5,[1,6,17]),
    (6,[6,7,10]),
    (2,[6,11,23]),
    (1,[1,2,6]),
    (1,[6,11,25]),
    (2,[16,16,19]),
    (1,[12,16,19]),
    (7,[15,16,22]),
    (3,[12,15,20]),
    (5,[15,20,25]),
    (6,[12,16,20]),
    (1,[10,20,21]),
    (2,[15,16,16]),
    (11,[12,15,16]),
    (20,[15,16,21]),
    (2,[1,5,15]),
    (16,[10,15,23]),
    (2,[1,15,25]),
    (1,[12,16,17]),
    (1,[10,16,17]),
    (2,[2,7,16]),
    (1,[2,16,25]),
    (1,[5,17,25]),
    (13,[7,10,12]),
    (1,[2,21,25]),
    (2,[7,10,26]),
    (1,[7,25,26]),
    (1,[1,25,26]),
    (38,[1,2,7]),
    (8,[1,2,5]),
    (2,[1,5,25]),
    (1,[5,10,25]),
    (1,[19,27]),
    (30,[23,27]),
    (1,[28]),
    (2,[9,28]),
    (2,[29]),
    (22,[9,29]),
    (1,[24,29]),
    (11,[16,29]),
    (5,[23,29]),
    (26,[21,30]),
    (1,[7,30]),
    (7,[1,30]),
    (4,[18,30]),
    (2,[4,31]),
    (21,[32]),
    (1,[3,32]),
    (28,[8,32]),
    (4,[14,32]),
    (1,[6,32]),
    (4,[19,32]),
    (1,[26,32]),
    (24,[7,32]),
    (5,[9,33]),
    (29,[22,33]),
    (4,[20,33]),
    (2,[16,33]),
    (22,[21,33]),
    (1,[18,33]),
    (1,[10,34]),
    (1,[17,35]),
    (12,[10,36]),
    (4,[7,37]),
    (8,[38]),
    (39,[3,38]),
    (2,[8,38]),
    (4,[13,38]),
    (14,[7,38]),
    (2,[5,38]),
    (1,[15,39]),
    (1,[17,39]),
    (51,[40]),
    (1,[8,40]),
    (5,[22,40]),
    (3,[20,40]),
    (2,[26,40]),
    (13,[41]),
    (1,[8,41]),
    (1,[14,41]),
    (3,[20,41]),
    (2,[21,41]),
    (1,[26,41]),
    (79,[23,41]),
    (2,[12,42]),
    (23,[7,43]),
    (6,[5,44]),
    (4,[2,44]),
    (4,[10,45]),
    (2,[3,46]),
    (67,[20,46]),
    (1,[7,46]),
    (2,[18,46]),
    (56,[9,47]),
    (33,[48]),
    (1,[8,48]),
    (26,[20,48]),
    (11,[21,48]),
    (3,[23,48]),
    (5,[1,48]),
    (2,[2,49]),
    (1,[10,50]),
    (1,[25,51]),
    (5,[10,52]),
    (100,[10,53]),
    (3,[25,54]),
    (1,[14,55]),
    (3,[6,55]),
    (8,[10,56]),
    (12,[10,57]),
    (1,[15,58]),
    (4,[25,59])]⟩

theorem terminalRootpmmpmpppmp_checked : combinationRootpmmpmpppmp.check polynomialsRootpmmpmpppmp boxRootpmmpmpppmp = true := by decide +kernel

theorem caseRootpmmpmpppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmp) : False :=
  Combination.false_of_check (boxRootpmmpmpppmp_sound S hp) (factorsRootpmmpmpppmp_sound S hp) terminalRootpmmpmpppmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
