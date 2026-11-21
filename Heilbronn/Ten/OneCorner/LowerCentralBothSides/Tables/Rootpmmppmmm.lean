module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmm

/-! Exact signed and affine deductions for rootpmmppmmm. -/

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

def pathRootpmmppmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) false]

def inputRootpmmppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((68241/500000),(617011/1000000)),((143771/1000000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(3291/5000)),((89367/250000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmm) : inputRootpmmppmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmm) (by decide +kernel) hp))) (boxRootpmmppmm_sound S (scope_sound (earlier := pathRootpmmppmm) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmm : List SignStep := [
   .box (0,6,9) true (10903188821/250000000000),
   .box (1,4,5) false (-626641397/500000000000),
   .box (2,3,5) true (18212510793/200000000000),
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
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,2,5,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,6,9) true),
   .plucker ⟨8,0,4,6,7⟩ (Bracket.fact (8,4,6) true),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,6,9) false)]

def tableRootpmmppmmm : List SFact := conclusions (initial ++ pathRootpmmppmmm) traceRootpmmppmmm

theorem signsRootpmmppmmm_checked :
    replaySigns inputRootpmmppmmm (initial ++ pathRootpmmppmmm) traceRootpmmppmmm = some tableRootpmmppmmm := by decide +kernel

theorem signsRootpmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmm) : AllHold (SFact.Holds V) tableRootpmmppmmm :=
  S.stage_signs hp (inputRootpmmppmmm_sound S hp) signsRootpmmppmmm_checked

def seedsRootpmmppmmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.floor (0,1,8) false,(188168621329/500000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(43712853429/125000000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.cost (0,6,8) false [],(93/1000)),
   (.cost (0,7,8) false [5,6],(347/500)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6],(279/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,8) false [6],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [],(93/1000)),
   (.cost (5,6,8) false [],(93/1000)),
   (.cost (5,7,8) false [6],(279/1000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,4) false .box,(120890021/156250000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,7,8) false .box,(3289676943/3906250000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,3,7) true .box,(707539070739/1000000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,7,8) false .box,(15993483411/25000000000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.cap (3,7,8) true .box,(975484803/1562500000)),
   (.cap (5,7,8) false .box,(320283588699/500000000000)),
   (.cap (7,8,9) true .box,(58422514177/100000000000))]

def ancestorsRootpmmppmmm : Array Endpoint := #[
   ]

theorem seedsRootpmmppmmm_checked :
    (seedsRootpmmppmmm.all (fun (b,v) => b.check inputRootpmmppmmm tableRootpmmppmmm ancestorsRootpmmppmmm v)) = true := by decide +kernel

def stepsRootpmmppmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [56,14,47],⟨67,false,(328079/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [63,33,47],⟨267,false,(22687/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [15,11,12,14,68],⟨58,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,10,46,56],⟨357,true,(1027/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,2,3,7⟩)) [29,15,41,6,63],⟨38,true,(114407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,5,6,7⟩)) [15,45,70,47,66],⟨68,true,(116951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [30,23,39,20,58],⟨249,true,(95579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [71,9,12],⟨37,true,(2887/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [56,12,70],⟨578,false,(318807/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [56,73,47],⟨67,false,(632207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,8,4,1) [5,6,7] false)) [51],⟨48,true,(248281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,6,9,1) [5,7] false)) [53],⟨69,true,(171651/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,8,9,1) [5,6,7] false)) [53],⟨89,true,(3883/6250)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,8,9,1) [5,6,7] true)) [52],⟨189,true,(71109/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [15,11,12,73,77],⟨58,true,(119293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,75,46,56],⟨357,true,(52957/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [37,2,81,6,57],⟨128,true,(2989/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,5,6,7⟩)) [15,45,82,47,76],⟨68,true,(118623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,4,8⟩)) [44,3,23,80,59],⟨49,true,(10001/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 2 4 7 9)) [43,6,36,78,74,15,57],⟨247,true,(99179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 3 4 9)) [8,49,39,15,86,41,55],⟨478,true,(98773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [83,9,12],⟨37,true,(145957/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [56,12,82],⟨578,false,(125973/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [56,85,47],⟨67,false,(126107/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [15,11,12,85,91],⟨58,true,(7491/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,89,46,56],⟨357,true,(53489/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,5,6,7⟩)) [15,45,92,47,90],⟨68,true,(60083/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [93,9,12],⟨37,true,(146489/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [56,12,92],⟨578,false,(314651/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [56,94,47],⟨67,false,(9828/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [15,11,12,94,97],⟨58,true,(120379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,95,46,56],⟨357,true,(107331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,5,6,7⟩)) [15,45,98,47,96],⟨68,true,(120351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [99,9,12],⟨37,true,(293331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [56,12,98],⟨578,false,(628779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [56,100,47],⟨67,false,(628807/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [15,11,12,100,103],⟨58,true,(120441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,101,46,56],⟨357,true,(13431/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,5,6,7⟩)) [15,45,104,47,102],⟨68,true,(6023/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [105,9,12],⟨37,true,(36681/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [56,12,104],⟨578,false,(628717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [56,106,47],⟨67,false,(314349/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [15,11,12,106,109],⟨58,true,(60239/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,107,46,56],⟨357,true,(107487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,5,6,7⟩)) [15,45,110,47,108],⟨68,true,(120477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [111,9,12],⟨37,true,(293487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [56,12,110],⟨578,false,(15717/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [56,112,47],⟨67,false,(628681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [15,11,12,112,115],⟨58,true,(30121/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,113,46,56],⟨357,true,(107499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,5,6,7⟩)) [15,45,116,47,114],⟨68,true,(24097/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [117,9,12],⟨37,true,(293499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [56,118,47],⟨67,false,(628673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,6,7,8⟩)) [15,11,12,118,120],⟨58,true,(120487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,119,46,56],⟨357,true,(107503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 5 7)) [18,15,24,6,19,121,52],⟨257,true,(95931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [123,4,12],⟨27,true,(281931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [122,9,12],⟨37,true,(293503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,8⟩)) [41,12,125,46,56],⟨357,true,(21501/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [126,9,12],⟨37,true,(58701/200000)⟩⟩]

def recordsRootpmmppmmm : Array Endpoint := recordsThrough seedsRootpmmppmmm stepsRootpmmppmmm 60

theorem recordsRootpmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmm) : RecordsHold A recordsRootpmmppmmm := by
  have hsigns := signsRootpmmppmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmm_sound S hp) records_empty seedsRootpmmppmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmm stepsRootpmmppmmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmm stepsRootpmmppmmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmm stepsRootpmmppmmm 60) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppmmm.drop 48).take 12) (by decide +kernel)
  exact h2

def factorsRootpmmppmmm : List PhysicalFactor := [
   ⟨.quadArea (7,2,3,4) false (.original (.scalar 61)) [6] 28 87 38 27,[((437787908817587/1000000000000000),[]),((258539070739/1000000000000),[1]),((-258539070739/1000000000000),[1,9]),((-449/1000),[2,3]),((449/1000),[2,8]),((707539070739/1000000000000),[3,9]),((-707539070739/1000000000000),[8]),((-449/1000),[9])]⟩,
   ⟨.quadArea (9,7,2,8) true (.original (.scalar 67)) [6] 36 49 37 35,[((-8649/1000000),[]),((-58422514177/100000000000),[1,9]),((449/1000),[1,11]),((13522514177/100000000000),[1,13]),((-449/1000),[8,11]),((-13522514177/100000000000),[8,13]),((449/1000),[9,10]),((13522514177/100000000000),[9,12])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,7,8) false 35,[((-279/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,7,9) false 36,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,8) false 33,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 34,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,6,7) false 40,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,7,9) false 43,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,7) false 22,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 23,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 26,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,6) true 5,[((-93/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) true 9,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,7,8) false 15,[((-347/500),[]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (0,5,7) true 12,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 13,[((-279/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,8) false 47,[((-93/1000),[]),((-1),[6,9]),(1,[6,11]),(1,[7,8]),((-1),[7,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (6,7,9) false 48,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (2,8,3,1,0) true true (.original (.scalar 50)),[((-1023/1000),[0,1]),((1023/1000),[0,10]),((9671190683/12500000000),[1,11])]⟩,
   ⟨.pentagon (0,2,8,9,1) true false (.original (.scalar 50)),[((-1023/1000),[0,1]),((9671190683/12500000000),[0,12]),((1023/1000),[1,13])]⟩,
   ⟨.pentagon (4,1,0,8,3) true true (.original (.scalar 64)),[((-251630492443/500000000000),[]),((251630492443/500000000000),[0]),((259869507557/500000000000),[0,3]),((-1023/1000),[0,10]),((251630492443/500000000000),[2,3]),((-1023/1000),[3,11]),((1023/1000),[10])]⟩,
   ⟨.relation (.quad (0,8,3,1) [5,6] false) true,[((-93/125),[]),(1,[0]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (0,2,3,7) [5,6] false) true,[((-93/125),[]),(1,[1,2]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.relation (.quad (0,2,6,7) [5] false) true,[((-449/1000),[]),(1,[1,7]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (1,2,8,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1,11]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.relation (.quad (1,5,8,9) [6,7] false) true,[((-93/125),[]),((-1),[0,4]),(1,[0,12]),(1,[4,11]),((-1),[5,10]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.relation (.quad (2,8,9,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,13]),(1,[9,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.quadSupport (2,8,1,0) true (.original (.scalar 54)) [5] (.opposite [5] [5] 12),[((87/125),[0,1]),((21/50),[0,10]),((-87/125),[1,11])]⟩,
   ⟨.quadSupport (9,1,0,6) false (.original (.scalar 53)) [5,7] (.standard 1),[((2805942193/6250000000),[0,6]),((-2805942193/6250000000),[0,12]),((2504357807/6250000000),[6,13]),((-2504357807/6250000000),[7,12])]⟩,
   ⟨.quadSupport (1,0,6,9) true (.original (.scalar 53)) [5,7] (.standard 1),[((-2805942193/6250000000),[0,6]),((53103/62500),[6,13]),((-53103/62500),[7,12])]⟩,
   ⟨.quadSupport (2,6,7,0) false (.original (.scalar 69)) [5] (.opposite [5] [5] 12),[((-33113/50000),[1,7]),((279/250),[1,9])]⟩,
   ⟨.quadSupport (2,8,7,0) false (.original (.scalar 63)) [5,6] (.opposite [5] [5,6] (199/10)),[((18507/10000),[1,9]),((-30274016589/25000000000),[1,11])]⟩,
   ⟨.quadSupport (8,9,0,2) false (.original (.scalar 57)) [6] (.standard 0),[((98882127321/100000000000),[1,11]),((-44942127321/100000000000),[1,13]),((44942127321/100000000000),[10,13]),((-44942127321/100000000000),[11,12])]⟩,
   ⟨.quadSupport (3,7,0,8) true (.original (.scalar 65)) [5,6] (.opposite [] [5,6] (139/10)),[((1044358947/1562500000),[2,8]),((-12927/10000),[8,11]),((-1044358947/1562500000),[9]),((12927/10000),[9,10])]⟩,
   ⟨.quadSupport (2,3,4,1) false (.original (.scalar 60)) [6,7] (.standard 1),[((-57067488843/250000000000),[0]),((-155344511157/250000000000),[0,1]),((53103/62500),[0,3]),((53103/62500),[1]),((-57067488843/250000000000),[1,2])]⟩,
   ⟨.quadSupport (3,4,1,2) true (.original (.scalar 60)) [6,7] (.opposite [6] [7] 12),[((-123655488843/250000000000),[]),((123655488843/250000000000),[0]),((-279/250),[0,1]),((155344511157/250000000000),[0,3]),((279/250),[1]),((123655488843/250000000000),[2,3])]⟩,
   ⟨.quadSupport (3,9,7,2) true (.original (.scalar 62)) [6] (.opposite [6] [] (149/20)),[((-13857/20000),[1,9]),((13857/20000),[1,13]),((81916832661/500000000000),[2,8]),((-81916832661/500000000000),[2,12]),((-428341832661/500000000000),[8,13]),((-81916832661/500000000000),[9]),((428341832661/500000000000),[9,12]),((81916832661/500000000000),[13])]⟩,
   ⟨.quadSupport (2,8,4,7) true (.original (.scalar 63)) [6] (.standard 0),[((-2508483411/25000000000),[1]),((2508483411/25000000000),[1,11]),((2697/5000),[3,9]),((-15993483411/25000000000),[3,11]),((-2697/5000),[8]),((2697/5000),[8,11]),((-2697/5000),[9,10]),((15993483411/25000000000),[10])]⟩,
   ⟨.quadSupport (8,9,7,2) false (.original (.scalar 67)) [6] (.opposite [6] [] (149/20)),[((-13857/20000),[1,9]),((58422514177/100000000000),[1,11]),((10862485823/100000000000),[1,13]),((-13857/20000),[8,11]),((13857/20000),[9,10]),((-10862485823/100000000000),[10,13]),((10862485823/100000000000),[11,12])]⟩]

def polynomialsRootpmmppmmm : List Polynomial := factorsRootpmmppmmm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmm) : ∀ p ∈ polynomialsRootpmmppmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmm_sound S hp) (signsRootpmmppmmm_sound S hp) (recordsRootpmmppmmm_sound S hp)
  decide +kernel

def midRootpmmppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((68241/500000),(617011/1000000)),((143771/1000000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(3291/5000)),((89367/250000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(249943/500000)),((26827/62500),(171459/200000)),((37733/200000),(380713/500000)),((3022/15625),(60441/125000)),((178613/250000),(86261/100000)),((165649/200000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmmm : List Cut := [
   ⟨17,9,true,(73601/200000)⟩,
   ⟨4,8,false,(315207/500000)⟩,
   ⟨16,4,true,(140047/1000000)⟩,
   ⟨14,5,true,(145097/1000000)⟩,
   ⟨15,9,true,(178613/250000)⟩,
   ⟨15,10,true,(165649/200000)⟩,
   ⟨27,6,true,(26827/62500)⟩,
   ⟨31,5,false,(100027/200000)⟩,
   ⟨42,8,false,(608933/1000000)⟩,
   ⟨32,8,false,(579/1000)⟩,
   ⟨4,8,false,(60441/125000)⟩,
   ⟨16,4,true,(17543/125000)⟩,
   ⟨14,5,true,(145207/1000000)⟩,
   ⟨18,7,false,(76211/100000)⟩,
   ⟨7,7,false,(380713/500000)⟩,
   ⟨31,5,false,(99981/200000)⟩,
   ⟨16,4,true,(140369/1000000)⟩,
   ⟨14,5,true,(145217/1000000)⟩,
   ⟨31,5,false,(249943/500000)⟩]

theorem midRootpmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmm) : midRootpmmppmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmm) : boxRootpmmppmmm.Holds x := by
  have hb := midRootpmmppmmm_sound S hp
  have hf := factorsRootpmmppmmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(249943/500000)),((26827/62500),(171459/200000)),((37733/200000),(380713/500000)),((3022/15625),(60441/125000)),((178613/250000),(86261/100000)),((165649/200000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmm.drop 0).take 19) (by decide +kernel)
  exact b0

def combinationRootpmmppmmm : Combination := ⟨[.coordinate 9 true,.coordinate 13 false,.coordinate 1 false,.coordinate 8 false,.coordinate 10 false,.coordinate 9 false,.coordinate 12 false,.physical 21,.coordinate 0 true,.coordinate 11 true,.coordinate 3 false,.coordinate 13 true,.physical 20,.coordinate 1 true,.coordinate 3 true,.coordinate 8 true,.coordinate 0 false,.coordinate 11 false,.coordinate 10 true,.physical 22,.physical 12,.physical 10,.physical 13,.physical 5,.physical 3,.coordinate 6 true,.physical 8,.physical 11,.physical 9,.physical 6,.physical 4,.physical 18,.physical 15,.coordinate 12 true,.physical 19,.physical 33,.physical 26,.physical 34,.physical 35,.physical 28,.physical 29,.physical 36,.physical 37,.physical 38,.physical 39,.physical 40,.physical 41,.physical 30,.physical 0,.physical 43,.physical 32,.coordinate 6 false,.physical 44,.physical 1,.physical 2,.physical 23,.physical 24,.physical 25],
   [(25,[0,1]),
    (14,[1,2]),
    (47,[3,4]),
    (97,[4,5]),
    (8,[6,7]),
    (6,[8,9,10]),
    (31,[8,11,12]),
    (3,[3,4,8]),
    (59,[1,3,8]),
    (336,[5,8,12]),
    (12,[0,7,13]),
    (8,[5,12,13]),
    (8,[1,7,13]),
    (51,[0,1,14]),
    (23,[0,6,15]),
    (211,[2,9,15]),
    (62,[3,9,15]),
    (20,[1,15,16]),
    (23,[1,3,15]),
    (62,[4,5,15]),
    (8,[12,15,17]),
    (7,[0,1,18]),
    (1,[0,2,9]),
    (178,[0,2,3]),
    (16,[0,3,10]),
    (2,[0,3,7]),
    (222,[0,5,12]),
    (27,[0,6,7]),
    (30,[1,2,18]),
    (91,[1,7,18]),
    (62,[12,18,19]),
    (4,[7,9,10]),
    (97,[5,11,12]),
    (26,[11,12,17]),
    (200,[11,12,19]),
    (3,[1,2,16]),
    (41,[12,16,17]),
    (26,[12,16,19]),
    (197,[2,4,5]),
    (11,[2,12,17]),
    (16,[1,3,10]),
    (102,[1,3,7]),
    (9,[4,5,7]),
    (493,[5,12,17]),
    (19,[6,7,17]),
    (1000,[15,20]),
    (62,[0,21]),
    (870,[3,21]),
    (42,[17,21]),
    (145,[4,22]),
    (59,[23]),
    (8,[13,23]),
    (120,[3,23]),
    (78,[24]),
    (8,[14,24]),
    (120,[24,25]),
    (174,[15,24]),
    (2,[0,24]),
    (190,[11,24]),
    (18,[16,24]),
    (966,[8,26]),
    (225,[0,26]),
    (502,[17,26]),
    (888,[27]),
    (887,[14,27]),
    (3,[18,27]),
    (16,[3,27]),
    (16,[15,28]),
    (9,[9,28]),
    (216,[11,28]),
    (2,[5,28]),
    (887,[6,28]),
    (18,[29]),
    (8,[13,29]),
    (97,[18,29]),
    (75,[3,29]),
    (288,[0,30]),
    (996,[16,30]),
    (46,[31]),
    (38,[2,31]),
    (75,[6,31]),
    (247,[32]),
    (9,[8,32]),
    (879,[13,32]),
    (510,[18,32]),
    (68,[32,33]),
    (212,[11,32]),
    (236,[3,32]),
    (2,[5,32]),
    (8,[2,34]),
    (70,[1,35]),
    (67,[12,36]),
    (17,[4,37]),
    (17,[4,38]),
    (19,[4,39]),
    (120,[4,40]),
    (187,[4,41]),
    (487,[4,42]),
    (201,[4,43]),
    (22,[4,44]),
    (64,[4,45]),
    (874,[1,45]),
    (27,[1,46]),
    (18,[9,47]),
    (11,[4,48]),
    (217,[1,49]),
    (7,[15,50]),
    (21,[18,50]),
    (6,[16,50]),
    (19,[2,50]),
    (75,[50,51]),
    (512,[5,50]),
    (18,[17,50]),
    (643,[4,52]),
    (80,[4,53]),
    (696,[5,54]),
    (116,[4,54]),
    (26,[19,54]),
    (247,[1,55]),
    (14,[4,56]),
    (371,[1,57])]⟩

theorem terminalRootpmmppmmm_checked : combinationRootpmmppmmm.check polynomialsRootpmmppmmm boxRootpmmppmmm = true := by decide +kernel

theorem caseRootpmmppmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmmm) : False :=
  Combination.false_of_check (boxRootpmmppmmm_sound S hp) (factorsRootpmmppmmm_sound S hp) terminalRootpmmppmmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
