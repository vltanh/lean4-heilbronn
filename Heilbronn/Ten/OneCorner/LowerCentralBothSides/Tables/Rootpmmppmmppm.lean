module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmpp

/-! Exact signed and affine deductions for rootpmmppmmppm. -/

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

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

def pathRootpmmppmmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,3,6) false]

def inputRootpmmppmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((144499/1000000),(617011/1000000)),((146753/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppm) : inputRootpmmppmmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppm) (by decide +kernel) hp))) (boxRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmppm : List SignStep := [
   .box (0,4,6) false (278479543/3125000000),
   .box (0,6,9) true (-2256172443/25000000000),
   .box (0,7,8) false (43137850659/500000000000),
   .box (1,4,5) false (-5035679343/1000000000000),
   .box (2,3,5) true (89328425541/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,5,6),[],3,Bracket.fact (5,6,3) true⟩,
   .extreme 8 3 true ⟨(0,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,5,8),[6],7,Bracket.fact (5,8,7) true⟩ false (523318940397/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmppmmppm : List SFact := conclusions (initial ++ pathRootpmmppmmppm) traceRootpmmppmmppm

theorem signsRootpmmppmmppm_checked :
    replaySigns inputRootpmmppmmppm (initial ++ pathRootpmmppmmppm) traceRootpmmppmmppm = some tableRootpmmppmmppm := by decide +kernel

theorem signsRootpmmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppm) : AllHold (SFact.Holds V) tableRootpmmppmmppm :=
  S.stage_signs hp (inputRootpmmppmmppm_sound S hp) signsRootpmmppmmppm_checked

def seedsRootpmmppmmppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨27,true,(286721/1000000)⟩ 0,(286721/1000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨48,true,(123331/500000)⟩ 1,(123331/500000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.ancestor ⟨67,true,(76103/250000)⟩ 2,(76103/250000)),
   (.ancestor ⟨78,true,(81/250)⟩ 3,(81/250)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 4,(428087/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 5,(148193/1000000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 6,(37697/250000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.ancestor ⟨189,true,(15487/125000)⟩ 7,(15487/125000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(160991/500000)⟩ 8,(160991/500000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(360711/1000000)⟩ 9,(360711/1000000)),
   (.ancestor ⟨245,true,(152023/1000000)⟩ 10,(152023/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(100721/1000000)⟩ 11,(100721/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨345,true,(133027/1000000)⟩ 12,(133027/1000000)),
   (.ancestor ⟨347,true,(50387/500000)⟩ 13,(50387/500000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.ancestor ⟨359,true,(189701/1000000)⟩ 14,(189701/1000000)),
   (.ancestor ⟨378,true,(21411/200000)⟩ 15,(21411/200000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 16,(119711/1000000)),
   (.ancestor ⟨458,true,(18399/125000)⟩ 17,(18399/125000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.ancestor ⟨478,true,(66583/500000)⟩ 18,(66583/500000)),
   (.ancestor ⟨567,true,(29603/250000)⟩ 19,(29603/250000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.ancestor ⟨569,true,(19139/125000)⟩ 20,(19139/125000)),
   (.ancestor ⟨589,true,(17953/100000)⟩ 21,(17953/100000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨27,false,(46229/62500)⟩ 22,(46229/62500)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.ancestor ⟨136,false,(675701/1000000)⟩ 23,(675701/1000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.ancestor ⟨168,false,(568713/1000000)⟩ 24,(568713/1000000)),
   (.ancestor ⟨235,false,(333939/500000)⟩ 25,(333939/500000)),
   (.cap (2,5,8) false .box,(523318940397/1000000000000)),
   (.ancestor ⟨369,false,(167671/250000)⟩ 26,(167671/250000))]

def ancestorsRootpmmppmmppm : Array Endpoint := #[
   recordAt recordsRootpmmppmmpp 109,
   recordAt recordsRootpmmppmmpp 86,
   recordAt recordsRootpmmppmmpp 167,
   recordAt recordsRootpmmppmmpp 15,
   recordAt recordsGlobalFinal 121,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 126,
   recordAt recordsRootpmmppmmpp 140,
   recordAt recordsRootpmmppmmpp 172,
   recordAt recordsRootpmmppmmpp 175,
   recordAt recordsRootpmmppmmpp 83,
   recordAt recordsRootpmmppmmpp 102,
   recordAt recordsRootpmmppmmpp 90,
   recordAt recordsRootpmmppmmpp 100,
   recordAt recordsGlobalFinal 122,
   recordAt recordsRootpmmppmmpp 103,
   recordAt recordsGlobalFinal 138,
   recordAt recordsRootpmmppmmpp 91,
   recordAt recordsRootpmmppmmpp 101,
   recordAt recordsRootpmmppmmpp 162,
   recordAt recordsRootpmmppmmpp 115,
   recordAt recordsRootpmmppmmpp 163,
   recordAt recordsRootpmmppmmpp 98,
   recordAt recordsRootpmmppmmpp 104,
   recordAt recordsRootpmmppmmpp 134,
   recordAt recordsRootpmmppmmpp 119,
   recordAt recordsRootpmmppmmpp 82]

theorem seedsRootpmmppmmppm_checked :
    (seedsRootpmmppmmppm.all (fun (b,v) => b.check inputRootpmmppmmppm tableRootpmmppmmppm ancestorsRootpmmppmmppm v)) = true := by decide +kernel

theorem ancestorsRootpmmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppm) : RecordsHold A ancestorsRootpmmppmmppm := by
  intro i hi
  have h : i < 27 := hi
  interval_cases i
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 109
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 86
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 167
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 15
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 121
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 140
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 172
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 175
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 83
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 102
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 90
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 100
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 122
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 103
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 138
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 91
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 101
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 162
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 115
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 163
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 98
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 104
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 134
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 119
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppm) (by decide +kernel) hp)) 82

def stepsRootpmmppmmppm : List AreaStep := [
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,3,true⟩) [48,37,18,17,44,46,7],⟨37,false,(150013/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [51,40,28,25,13,15,16],⟨136,true,(191773/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [51,40,28,25,21,32,34],⟨367,true,(13619/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [51,40,28,25,23,33,35],⟨369,true,(174977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [20,27,55],⟨237,true,(32219/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [20,29,56],⟨239,true,(360977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [40,58,42,20,41,22,50],⟨689,true,(12073/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [28,29,59],⟨289,true,(35323/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [43,14,4,2,12,19,60],⟨589,true,(35907/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [51,40,28,25,57,32,34],⟨367,true,(136227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [51,40,28,25,58,33,35],⟨369,true,(10939/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [20,27,62],⟨237,true,(322227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [20,29,63],⟨239,true,(5641/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [51,40,28,25,64,32,34],⟨367,true,(68117/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [51,40,28,25,65,33,35],⟨369,true,(175033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [20,27,66],⟨237,true,(161117/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [20,29,67],⟨239,true,(361033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [40,69,61,20,41,22,50],⟨689,true,(6037/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [28,29,70],⟨289,true,(8831/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [43,14,4,2,12,19,71],⟨589,true,(11221/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [51,40,28,25,68,32,34],⟨367,true,(27247/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [51,40,28,25,69,33,35],⟨369,true,(87517/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [20,27,73],⟨237,true,(64447/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [20,29,74],⟨239,true,(180517/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [51,40,28,25,76,33,35],⟨369,true,(35007/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [20,29,77],⟨239,true,(72207/200000)⟩⟩]

def recordsRootpmmppmmppm : Array Endpoint := recordsThrough seedsRootpmmppmmppm stepsRootpmmppmmppm 26

theorem recordsRootpmmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppm) : RecordsHold A recordsRootpmmppmmppm := by
  have hsigns := signsRootpmmppmmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmppm_sound S hp) (ancestorsRootpmmppmmppm_sound S hp) seedsRootpmmppmmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmppm stepsRootpmmppmmppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmmppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmppm stepsRootpmmppmmppm 26) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmmppm.drop 24).take 2) (by decide +kernel)
  exact h1

def factorsRootpmmppmmppm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,43,14,2,4,0,0,0⟩,[((8508690683/12500000000),[0,1]),((-9671190683/12500000000),[0,4]),((-9671190683/12500000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,53,32,9,6,0,1,3⟩,[((-93/1000),[0]),((150013/200000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.endpoint (0,3,5) true 6,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.relation (.quad (0,2,8,3) [6] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩]

def polynomialsRootpmmppmmppm : List Polynomial := factorsRootpmmppmmppm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppm) : ∀ p ∈ polynomialsRootpmmppmmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmppm_sound S hp) (signsRootpmmppmmppm_sound S hp) (recordsRootpmmppmmppm_sound S hp)
  decide +kernel

def midRootpmmppmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((144499/1000000),(617011/1000000)),((146753/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((147969/1000000),(38279/62500)),((40331/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmmppm : List Cut := [
   ⟨3,2,true,(461749/1000000)⟩,
   ⟨1,4,true,(147969/1000000)⟩,
   ⟨2,5,true,(40331/250000)⟩,
   ⟨0,4,false,(38279/62500)⟩]

theorem midRootpmmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppm) : midRootpmmppmmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppm) : boxRootpmmppmmppm.Holds x := by
  have hb := midRootpmmppmmppm_sound S hp
  have hf := factorsRootpmmppmmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((147969/1000000),(38279/62500)),((40331/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmppm.drop 0).take 4) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
