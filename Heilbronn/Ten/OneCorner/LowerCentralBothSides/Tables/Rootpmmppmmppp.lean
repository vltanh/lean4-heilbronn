module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmpp

/-! Exact signed and affine deductions for rootpmmppmmppp. -/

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

def pathRootpmmppmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,3,6) true]

def inputRootpmmppmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((144499/1000000),(617011/1000000)),((146753/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppp) : inputRootpmmppmmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppp) (by decide +kernel) hp))) (boxRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmppp : List SignStep := [
   .box (0,4,6) false (278479543/3125000000),
   .box (0,6,9) true (-2256172443/25000000000),
   .box (0,7,8) false (43137850659/500000000000),
   .box (1,4,5) false (-5035679343/1000000000000),
   .box (2,3,5) true (89328425541/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),1,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,5,8),[6],7,Bracket.fact (5,8,7) true⟩ false (523318940397/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmppmmppp : List SFact := conclusions (initial ++ pathRootpmmppmmppp) traceRootpmmppmmppp

theorem signsRootpmmppmmppp_checked :
    replaySigns inputRootpmmppmmppp (initial ++ pathRootpmmppmmppp) traceRootpmmppmmppp = some tableRootpmmppmmppp := by decide +kernel

theorem signsRootpmmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppp) : AllHold (SFact.Holds V) tableRootpmmppmmppp :=
  S.stage_signs hp (inputRootpmmppmmppp_sound S hp) signsRootpmmppmmppp_checked

def seedsRootpmmppmmppp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6],(347/500)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,1,8) false [5,6],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.ancestor ⟨27,true,(286721/1000000)⟩ 1,(286721/1000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.cost (0,3,5) true [6],(279/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,7) true [5,6],(347/500)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 3,(156869/1000000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [6],(279/1000)),
   (.ancestor ⟨67,true,(76103/250000)⟩ 4,(76103/250000)),
   (.ancestor ⟨69,true,(171651/500000)⟩ 5,(171651/500000)),
   (.cost (0,7,8) false [5,6],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.ancestor ⟨136,true,(191563/1000000)⟩ 6,(191563/1000000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 7,(37697/250000)),
   (.ancestor ⟨156,true,(101829/1000000)⟩ 8,(101829/1000000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.ancestor ⟨159,true,(119143/1000000)⟩ 9,(119143/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(15487/125000)⟩ 10,(15487/125000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [6],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨367,true,(67991/500000)⟩ 11,(67991/500000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨369,true,(174711/1000000)⟩ 12,(174711/1000000)),
   (.ancestor ⟨378,true,(21411/200000)⟩ 13,(21411/200000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 14,(119711/1000000)),
   (.ancestor ⟨567,true,(29603/250000)⟩ 15,(29603/250000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,3,5) true .box,(136560843/250000000)),
   (.ancestor ⟨37,false,(768077/1000000)⟩ 16,(768077/1000000)),
   (.ancestor ⟨78,false,(409931/500000)⟩ 17,(409931/500000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (2,8,9) true .box,(3021290301/3906250000))]

def ancestorsRootpmmppmmppp : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsRootpmmppmmpp 109,
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 124,
   recordAt recordsRootpmmppmmpp 167,
   recordAt recordsRootpmmppmmpp 14,
   recordAt recordsRootpmmppmmpp 105,
   recordAt recordsGlobalFinal 126,
   recordAt recordsRootpmmppmmpp 144,
   recordAt recordsRootpmmppmmpp 164,
   recordAt recordsRootpmmppmmpp 140,
   recordAt recordsRootpmmppmmpp 170,
   recordAt recordsRootpmmppmmpp 174,
   recordAt recordsRootpmmppmmpp 103,
   recordAt recordsGlobalFinal 138,
   recordAt recordsRootpmmppmmpp 162,
   recordAt recordsRootpmmppmmpp 96,
   recordAt recordsRootpmmppmmpp 99]

theorem seedsRootpmmppmmppp_checked :
    (seedsRootpmmppmmppp.all (fun (b,v) => b.check inputRootpmmppmmppp tableRootpmmppmmppp ancestorsRootpmmppmmppp v)) = true := by decide +kernel

theorem ancestorsRootpmmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppp) : RecordsHold A ancestorsRootpmmppmmppp := by
  intro i hi
  have h : i < 18 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 109
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 167
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 14
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 105
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 164
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 140
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 170
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 174
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 103
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 138
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 162
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 96
  · exact S.area_record (recordsRootpmmppmmpp_sound S (scope_sound (earlier := pathRootpmmppmmpp) (later := pathRootpmmppmmppp) (by decide +kernel) hp)) 99

def stepsRootpmmppmmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [44,20,9],⟨16,false,(595197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,9,14],⟨367,false,(74133/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,35,9],⟨67,false,(107819/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [37,9,15],⟨39,true,(611013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,1,0,12,48],⟨15,true,(121139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,6,7,8⟩)) [11,14,9,16,48],⟨68,true,(73101/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,8⟩)) [22,2,26,56,52],⟨158,true,(6883/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,8⟩)) [53,49,38,14,10],⟨678,false,(39093/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [17,10,23,4,18,8,44],⟨257,true,(23907/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 9)) [17,55,24,4,19,8,44],⟨259,true,(174437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 5 6 8)) [22,11,41,0,58,9,47],⟨168,true,(42709/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [62,55,29,9,27,11,44],⟨689,true,(90747/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 6 8)) [31,11,41,4,32,9,47],⟨268,true,(10107/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 3 6 8)) [36,1,62,10,21,14,49],⟨136,true,(42437/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 5 6 8)) [22,16,41,1,62,12,54],⟨158,true,(178183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 7 8)) [10,66,38,56,11,23,49],⟨135,true,(184441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 3 5 7)) [8,25,12,65,10,22,52],⟨357,true,(4887/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 5 7 8)) [12,62,16,22,13,25,52],⟨578,true,(189019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 5 6 8)) [41,7,57,61,13,34,51],⟨56,true,(111593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 3 7 8)) [10,41,38,70,11,40,49],⟨356,true,(2319/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 5 7)) [60,57,12,64,5,41,59],⟨25,true,(136957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [22,56,70],⟨16,true,(334561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,8))) [62,45,57],⟨16,false,(281361/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,8))) [45,73,57],⟨168,false,(398997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [60,72,12],⟨27,true,(87373/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [71,9,70],⟨35,true,(320543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [68,48,12],⟨35,false,(479597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [48,77,12],⟨357,false,(177267/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [12,70,40],⟨67,true,(64601/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,8))) [70,57,41],⟨58,true,(70159/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [49,12,69],⟨58,false,(537843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,8,9))) [57,15,63],⟨89,true,(335499/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,8))) [31,64,41],⟨258,true,(28707/100000)⟩⟩,
   ⟨.support (.pentagon (1,9,3,8,6) false) [27,75],⟨189,true,(85091/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [43,17,72,56,80,25,33],⟨567,true,(120647/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [44,65,9,73,46,50],⟨169,false,(11281/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,8,9,false⟩) [74,22,70,56,83,85,63],⟨589,true,(263243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,5),6,2,8,false⟩) [78,71,70,9,6,30,84],⟨268,true,(16329/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,5),6,3,7,false⟩) [78,71,70,9,10,68],⟨367,true,(205691/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,5),6,5,7,false⟩) [78,71,70,9,12,79],⟨567,false,(44397/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,1,true⟩) [48,68,12,77,0,1],⟨15,true,(15833/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,2,false⟩) [48,68,12,77,4,76],⟨25,true,(82479/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,7,8,false⟩) [48,68,12,77,49,38],⟨578,false,(14619/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,7,false⟩) [48,90,80,9,48],⟨67,false,(234693/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,8,false⟩) [48,90,80,9,11,16],⟨68,true,(149999/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,7,8,false⟩) [48,90,80,9,49,38],⟨678,false,(330789/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,5),6,1,3,true⟩) [82,41,96,70,0,67,21],⟨136,true,(254101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,5),6,3,7,false⟩) [82,41,96,70,10,68,38],⟨367,true,(116603/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,5),6,8,9,false⟩) [82,41,96,70,83,88],⟨689,true,(592/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [95,86,12,70,3,27,28],⟨159,true,(32463/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,7,false⟩) [95,86,12,70,10,99],⟨357,true,(44917/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,3,8,true⟩) [87,42,28,25,21,36,39],⟨378,true,(22083/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [51,100,34,89,17,66,101],⟨156,true,(54733/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [44,98,9],⟨16,false,(532659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,8) 5)) [45,92,81],⟨158,false,(402301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [60,93,12],⟨27,true,(377493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [48,102,12],⟨35,false,(112623/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,99,9],⟨67,false,(441871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,5,8) 6)) [70,96,41],⟨58,true,(11081/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [12,70,86],⟨67,true,(8131/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [109,12,86],⟨56,false,(3566/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,8) 6)) [31,89,41],⟨258,true,(39579/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,6,7,8⟩)) [11,111,9,16,48],⟨68,true,(18807/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,3,6⟩)) [71,92,104,77,112],⟨135,true,(109049/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,3,7⟩)) [115,12,23,77,79],⟨15,true,(70647/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,8⟩)) [104,110,116,41,112],⟨158,true,(113827/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,7,8⟩)) [23,110,117,12,94],⟨15,true,(463/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,6,7,8⟩)) [12,41,110,86,112],⟨578,true,(112673/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,2,7,8⟩)) [113,23,17,119,106],⟨257,true,(125289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,5,7,8⟩)) [111,41,114,86,97],⟨56,true,(73157/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,5,7,8⟩)) [111,41,114,86,112],⟨678,true,(212069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,5,6,8⟩)) [16,86,12,122,109],⟨578,true,(234121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,5,6⟩)) [120,25,33,23,91],⟨127,true,(57157/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [17,10,23,4,124,77,44],⟨257,true,(32923/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 5 6 8)) [104,11,41,0,117,9,108],⟨168,true,(45677/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 5 6 7 8)) [86,11,123,9,41,10,108],⟨678,true,(233613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 3 6 8)) [36,1,126,10,21,111,49],⟨136,true,(26473/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 3 5 7)) [77,25,12,128,10,104,105],⟨357,true,(244809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 3 7 8)) [10,41,103,121,11,86,49],⟨356,true,(121511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 5 7)) [125,114,12,89,107,41,97],⟨25,true,(50689/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [130,9,121],⟨35,true,(14433/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [129,48,12],⟨35,false,(107567/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [129,48,132],⟨57,false,(162443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [129,132,12],⟨37,true,(349317/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [12,121,86],⟨67,true,(359961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [136,114,127],⟨78,true,(74403/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [43,17,131,118,136,25,33],⟨567,true,(125089/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,5),6,0,7,false⟩) [133,130,121,9,48,134],⟨67,false,(210131/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,5),6,3,7,false⟩) [133,130,121,9,135,129],⟨367,true,(250213/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,8,false⟩) [48,140,136,9,11,137],⟨68,true,(32721/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,7,8,false⟩) [48,140,136,9,49,103],⟨678,false,(35577/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,6,8,true⟩) [139,138,12,121,141,142],⟨568,false,(88223/1000000)⟩⟩]

def recordsRootpmmppmmppp : Array Endpoint := recordsThrough seedsRootpmmppmmppp stepsRootpmmppmmppp 92

theorem recordsRootpmmppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppp) : RecordsHold A recordsRootpmmppmmppp := by
  have hsigns := signsRootpmmppmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmppp_sound S hp) (ancestorsRootpmmppmmppp_sound S hp) seedsRootpmmppmmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmppp stepsRootpmmppmmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmppp stepsRootpmmppmmppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmmppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmppp stepsRootpmmppmmppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppmmppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmmppp stepsRootpmmppmmppp 92) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmppmmppp.drop 72).take 20) (by decide +kernel)
  exact h3

def endRootpmmppmmppp : ScalarEnd := .interval 41 143

theorem terminalRootpmmppmmppp_checked : endRootpmmppmmppp.check tableRootpmmppmmppp recordsRootpmmppmmppp = true := by decide +kernel

theorem caseRootpmmppmmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmmppp) : False :=
  S.scalar_end (signsRootpmmppmmppp_sound S hp) (recordsRootpmmppmmppp_sound S hp) terminalRootpmmppmmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
