module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmpp

/-! Exact signed and affine deductions for rootpmmppmppm. -/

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

def pathRootpmmppmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true,Bracket.fact (4,6,8) false]

def inputRootpmmppmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(389799/500000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppm) : inputRootpmmppmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp))) (boxRootpmmppmpp_sound S (scope_sound (earlier := pathRootpmmppmpp) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmppm : List SignStep := [
   .box (0,6,9) true (-905189523/250000000000),
   .box (0,7,8) false (19054062133/500000000000),
   .box (1,4,5) false (-3087157733/1000000000000),
   .box (2,3,5) true (90221658693/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,6,7),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 3 4 true ⟨(0,6,8),[],4,Bracket.fact (0,6,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (6,1,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (2,6,4) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (6,9,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 3 4 true ⟨(6,7,8),[],4,Bracket.fact (6,7,4) false⟩,
   .extreme 4 9 true ⟨(6,7,8),[],9,Bracket.fact (6,7,9) false⟩,
   .extreme 9 1 true ⟨(6,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(6,7,9),[],2,Bracket.fact (6,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,6,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true)]

def tableRootpmmppmppm : List SFact := conclusions (initial ++ pathRootpmmppmppm) traceRootpmmppmppm

theorem signsRootpmmppmppm_checked :
    replaySigns inputRootpmmppmppm (initial ++ pathRootpmmppmppm) traceRootpmmppmppm = some tableRootpmmppmppm := by decide +kernel

theorem signsRootpmmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppm) : AllHold (SFact.Holds V) tableRootpmmppmppm :=
  S.stage_signs hp (inputRootpmmppmppm_sound S hp) signsRootpmmppmppm_checked

def seedsRootpmmppmppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 1,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 2,(148193/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(288201/1000000)⟩ 3,(288201/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 4,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(286697/1000000)⟩ 5,(286697/1000000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 6,(60101/500000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 7,(123477/1000000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 8,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [6],(279/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,6,8) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 9,(59437/500000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,6,9) true .box,(559115865671/1000000000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.cap (3,7,8) true .box,(975484803/1562500000))]

def ancestorsRootpmmppmppm : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 123,
   recordAt recordsGlobalFinal 128,
   recordAt recordsRootpmmppmpp 32,
   recordAt recordsGlobalFinal 131,
   recordAt recordsRootpmmppmpp 33,
   recordAt recordsGlobalFinal 136,
   recordAt recordsGlobalFinal 132,
   recordAt recordsGlobalFinal 127,
   recordAt recordsGlobalFinal 140]

theorem seedsRootpmmppmppm_checked :
    (seedsRootpmmppmppm.all (fun (b,v) => b.check inputRootpmmppmppm tableRootpmmppmppm ancestorsRootpmmppmppm v)) = true := by decide +kernel

theorem ancestorsRootpmmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppm) : RecordsHold A ancestorsRootpmmppmppm := by
  intro i hi
  have h : i < 10 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsRootpmmppmpp_sound S (scope_sound (earlier := pathRootpmmppmpp) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 32
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 131
  · exact S.area_record (recordsRootpmmppmpp_sound S (scope_sound (earlier := pathRootpmmppmpp) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 33
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 127
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppm) (by decide +kernel) hp)) 140

def stepsRootpmmppmppm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,9⟩)) [34,12,47,7,63],⟨249,true,(13079/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 6 8)) [45,21,52,17,50,18,72],⟨126,true,(38581/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [26,37,52,17,28,35,71],⟨168,true,(71693/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [6,52,10,42,7,50,71],⟨68,true,(24023/200000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [36,71],⟨247,true,(109533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [34],⟨124,false,(721/1000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,30,15,3,16,31,55],⟨567,true,(59671/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [65,35,25,75,29,74,47],⟨469,true,(94229/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,6,8,true⟩) [79,78,27,20,76,42,52],⟨678,true,(50327/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [66,43,33,20,26,39,81],⟨467,true,(119563/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [66,43,33,20,28,40,54],⟨478,true,(71543/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [70,56,33,31,21,42,44],⟨278,true,(6371/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,0,2,false⟩) [72,52,50,45,6,7,9],⟨26,true,(162829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [72,52,50,45,17,18,21],⟨126,true,(987/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,36,78,85],⟨267,true,(67489/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,38,74,44],⟨269,true,(72371/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,4,9,false⟩) [73,82,50,49,47,53,54],⟨469,true,(48427/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [14,13,80],⟨67,true,(152671/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [83,27,31],⟨146,true,(305563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [84,27,32],⟨148,true,(164543/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,88,49],⟨237,true,(160489/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,89,51],⟨239,true,(165371/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,52,37,92,21,45,68],⟨246,true,(1482/15625)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [94,71],⟨247,true,(126013/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,30,15,3,91,31,82],⟨567,true,(61941/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [66,43,33,20,92,96,90],⟨467,true,(31257/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [66,43,33,20,93,40,54],⟨478,true,(74443/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,4,false⟩) [71,45,96,35,62,63],⟨46,false,(745029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,94,97,85],⟨267,true,(72719/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,95,74,44],⟨269,true,(152623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [14,13,98],⟨67,true,(154941/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [99,27,31],⟨146,true,(77757/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [100,27,32],⟨148,true,(167443/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,102,49],⟨237,true,(165719/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,103,51],⟨239,true,(338623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [108,29,47,22,69],⟨249,true,(1653/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,52,37,105,21,45,68],⟨246,true,(19101/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,110,45],⟨234,true,(56301/200000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [107,71],⟨247,true,(3253/25000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [111],⟨124,false,(143699/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [58,19,8,3,104,31,102],⟨567,true,(31343/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,6,true⟩) [113,112,27,20,60,86,101],⟨67,false,(317163/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [66,43,33,20,105,110,90],⟨467,true,(63137/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [66,43,33,20,106,40,54],⟨478,true,(149709/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,4,false⟩) [71,45,110,35,62,63],⟨46,false,(74501/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,107,112,85],⟨267,true,(29609/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,108,109,44],⟨269,true,(77389/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [14,13,114],⟨67,true,(77843/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [116,27,31],⟨146,true,(156137/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [117,27,32],⟨148,true,(335709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,119,49],⟨237,true,(66809/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,120,51],⟨239,true,(170389/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [125,29,47,22,69],⟨249,true,(106161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,52,37,122,21,45,68],⟨246,true,(47827/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,127,45],⟨234,true,(140827/500000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [124,71],⟨247,true,(131143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [128],⟨124,false,(359173/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [58,19,8,3,121,31,119],⟨567,true,(25173/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,8,false⟩) [115,131,14,13,9,42,85],⟨258,true,(9431/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,6,true⟩) [130,129,27,20,60,86,118],⟨67,false,(634299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [66,43,33,20,122,127,90],⟨467,true,(126557/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [66,43,33,20,123,40,54],⟨478,true,(74913/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,4,false⟩) [71,45,127,35,62,63],⟨46,false,(149001/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,124,129,85],⟨267,true,(74347/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,125,126,44],⟨269,true,(155401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [14,13,131],⟨67,true,(62373/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [134,27,31],⟨146,true,(312557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [135,27,32],⟨148,true,(167913/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,137,49],⟨237,true,(167347/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,138,51],⟨239,true,(341401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [143,29,47,22,69],⟨249,true,(106267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,52,37,140,21,45,68],⟨246,true,(11961/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,145,45],⟨234,true,(35211/125000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [142,71],⟨247,true,(65699/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [146],⟨124,false,(89789/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [58,19,8,3,139,31,137],⟨567,true,(63001/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [133,149,14,13,2,140,27],⟨145,true,(9117/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,6,true⟩) [148,147,27,20,60,86,136],⟨67,false,(158573/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [66,43,33,20,140,145,90],⟨467,true,(63311/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [66,43,33,20,141,40,54],⟨478,true,(149843/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,4,false⟩) [71,45,145,35,62,63],⟨46,false,(186251/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,142,147,85],⟨267,true,(18607/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,143,144,44],⟨269,true,(7779/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [14,13,149],⟨67,true,(156001/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [152,27,31],⟨146,true,(156311/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [153,27,32],⟨148,true,(335843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,155,49],⟨237,true,(41857/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,156,51],⟨239,true,(17079/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,6⟩)) [145,2,158,7,148],⟨46,true,(104191/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [161,29,47,22,69],⟨249,true,(53149/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 4 5)) [18,13,150,86,19,162,60],⟨245,true,(51937/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [160,29,43,23,161,27,148],⟨379,true,(20629/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,52,37,158,21,45,68],⟨246,true,(5981/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,166,45],⟨234,true,(8803/31250)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [160,71],⟨247,true,(131461/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [167],⟨124,false,(22447/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [58,19,8,3,157,31,155],⟨567,true,(63019/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,3,false⟩) [151,170,14,13,6,35,160],⟨235,true,(35333/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [169,168,27,20,59,6,63],⟨37,false,(743023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,6,true⟩) [169,168,27,20,60,86,154],⟨67,false,(634291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [66,43,33,20,158,166,90],⟨467,true,(126637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [66,43,33,20,159,40,54],⟨478,true,(29969/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [72,52,50,45,171,164,132],⟨256,true,(20887/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,160,168,85],⟨267,true,(4653/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,161,163,44],⟨269,true,(9727/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [72,52,50,45,165,53,57],⟨679,true,(18963/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [14,13,170],⟨67,true,(156019/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [174,27,31],⟨146,true,(312637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [175,27,32],⟨148,true,(67169/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,177,49],⟨237,true,(20931/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,178,51],⟨239,true,(5338/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [184,29,47,22,69],⟨249,true,(106307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [181,37,52,17,182,35,71],⟨168,true,(155551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,52,37,181,21,45,68],⟨246,true,(47849/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [50,25,186],⟨138,true,(341551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,187,45],⟨234,true,(140849/500000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [183,71],⟨247,true,(131477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [189],⟨124,false,(359151/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [58,19,8,3,180,31,177],⟨567,true,(126047/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [58,19,8,3,77,186,42],⟨568,true,(51889/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,6,8,true⟩) [191,190,27,20,186,42,52],⟨678,true,(104449/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [66,43,33,20,181,187,90],⟨467,true,(1583/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [70,179,33,31,19,176,41],⟨257,true,(99971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,183,190,85],⟨267,true,(74453/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,184,185,44],⟨269,true,(155647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [196,8,14],⟨27,true,(285971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [14,13,192],⟨67,true,(312047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [195,27,31],⟨146,true,(977/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,197,49],⟨237,true,(167453/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,198,51],⟨239,true,(341647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [49,50,194],⟨378,true,(290449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [203,29,47,22,69],⟨249,true,(10631/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [202,29,43,23,203,27,191],⟨379,true,(51581/500000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [202,71],⟨247,true,(131481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [58,19,8,3,200,31,197],⟨567,true,(2521/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [173,208,14,13,2,201,27],⟨145,true,(145893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,3,false⟩) [173,208,14,13,6,35,202],⟨235,true,(141341/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [191,207,27,20,61,9,64],⟨78,false,(202337/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [66,43,33,20,201,187,90],⟨467,true,(126641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [72,52,50,45,24,209,30],⟨156,true,(132631/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,202,207,85],⟨267,true,(148909/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,203,205,44],⟨269,true,(38913/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [72,52,50,45,206,53,57],⟨679,true,(47409/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [14,13,208],⟨67,true,(6241/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [212,27,31],⟨146,true,(312641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,214,49],⟨237,true,(334909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,215,51],⟨239,true,(85413/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,6⟩)) [187,2,218,7,191],⟨46,true,(208399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 4 5)) [18,13,209,86,19,221,60],⟨245,true,(103881/1000000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [219,71],⟨247,true,(65741/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [72,52,50,45,210,222,132],⟨256,true,(52219/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [72,52,50,45,219,223,85],⟨267,true,(14891/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,220,205,44],⟨269,true,(155653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,225,49],⟨237,true,(33491/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,226,51],⟨239,true,(341653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [228,29,47,22,69],⟨249,true,(106311/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [72,52,50,45,228,229,44],⟨269,true,(77827/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,230,51],⟨239,true,(170827/500000)⟩⟩]

def recordsRootpmmppmppm : Array Endpoint := recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 158

private theorem areaRootpmmppmppmSlice0 :
    runArea tableRootpmmppmppm (seedRecords seedsRootpmmppmppm) ((stepsRootpmmppmppm.drop 0).take 20) =
      some (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 20) := by decide +kernel

private theorem areaRootpmmppmppmSlice1 :
    runArea tableRootpmmppmppm (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 20) ((stepsRootpmmppmppm.drop 20).take 20) =
      some (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 40) := by decide +kernel

private theorem areaRootpmmppmppmSlice2 :
    runArea tableRootpmmppmppm (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 40) ((stepsRootpmmppmppm.drop 40).take 20) =
      some (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 60) := by decide +kernel

private theorem areaRootpmmppmppmSlice3 :
    runArea tableRootpmmppmppm (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 60) ((stepsRootpmmppmppm.drop 60).take 20) =
      some (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 80) := by decide +kernel

private theorem areaRootpmmppmppmSlice4 :
    runArea tableRootpmmppmppm (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 80) ((stepsRootpmmppmppm.drop 80).take 20) =
      some (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 100) := by decide +kernel

private theorem areaRootpmmppmppmSlice5 :
    runArea tableRootpmmppmppm (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 100) ((stepsRootpmmppmppm.drop 100).take 20) =
      some (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 120) := by decide +kernel

private theorem areaRootpmmppmppmSlice6 :
    runArea tableRootpmmppmppm (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 120) ((stepsRootpmmppmppm.drop 120).take 20) =
      some (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 140) := by decide +kernel

private theorem areaRootpmmppmppmSlice7 :
    runArea tableRootpmmppmppm (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 140) ((stepsRootpmmppmppm.drop 140).take 18) =
      some (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 158) := by decide +kernel

theorem recordsRootpmmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppm) : RecordsHold A recordsRootpmmppmppm := by
  have hsigns := signsRootpmmppmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmppm_sound S hp) (ancestorsRootpmmppmppm_sound S hp) seedsRootpmmppmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 20) :=
    S.run_area hsigns hbase areaRootpmmppmppmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 40) :=
    S.run_area hsigns h0 areaRootpmmppmppmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 60) :=
    S.run_area hsigns h1 areaRootpmmppmppmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 80) :=
    S.run_area hsigns h2 areaRootpmmppmppmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 100) :=
    S.run_area hsigns h3 areaRootpmmppmppmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 120) :=
    S.run_area hsigns h4 areaRootpmmppmppmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 140) :=
    S.run_area hsigns h5 areaRootpmmppmppmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmppm stepsRootpmmppmppm 158) :=
    S.run_area hsigns h6 areaRootpmmppmppmSlice7
  exact h7

def factorsRootpmmppmppm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,58,19,3,8,0,0,0⟩,[((8508690683/12500000000),[0,1]),((-9671190683/12500000000),[0,4]),((-9671190683/12500000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,172,48,14,11,0,1,4⟩,[((-93/1000),[0]),((743023/1000000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,8),6,0,2,false⟩,72,52,50,45,6,7,9⟩,[((-11194364202801/500000000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((259869507557/500000000000),[1,7]),((-93/1000),[1,11])]⟩,
   ⟨.endpoint (2,7,9) false 43,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (3,4,8) true 46,[((721/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,8) true 204,[((-290449/1000000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,7) false 49,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,7,9) false 53,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,8) false 52,[((-93/1000),[]),((-1),[3,7]),(1,[3,11]),(1,[6]),((-1),[6,11]),(1,[7,10]),((-1),[10])]⟩,
   ⟨.endpoint (1,2,5) false 19,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 29,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 218,[((-312641/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,6,7) true 31,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,5) true 11,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,5,7) true 14,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,6) false 13,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 217,[((-6241/20000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,1,6,3) [7] true (.standard 0),(1,3,4),(1,4,6),(3,4,6),true,false,true,(2697/5000),67,218⟩,[((1527375691419361/12500000000000000),[]),((226759/1000000),[0]),((4780114579/12500000000),[0,3]),((-7614602079/12500000000),[0,6]),((-312641/1000000),[2,3]),((2697/5000),[2,6]),((-872102079/12500000000),[3,7]),((872102079/12500000000),[6]),((-2697/5000),[7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,60⟩,[((-526064159817/2500000000000),[]),((-671965377/2500000000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,4) true,(0,2,4),(0,4,6),(0,2,6),true,false,true,(1023/1000),7,154⟩,[((-19485020867/62500000000),[]),((-69499/250000),[1]),((1023/1000),[1,7]),((-104617/250000),[3,7]),((104617/250000),[6])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,7) true,(0,2,7),(0,6,7),(0,2,6),true,true,true,(1023/1000),199,173⟩,[((-181388831561/1000000000000),[]),((1023/1000),[1,7]),((-388709/1000000),[1,9]),((285971/1000000),[6,9]),((-285971/1000000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (3,4,9,7,2) true,(2,3,4),(2,3,7),(3,4,7),true,true,true,(1023/1000),71,227⟩,[((3170106976840913/25000000000000000),[]),((68809/100000),[1]),((-16677988843/250000000000),[1,2]),((-155344511157/250000000000),[1,9]),((-33491/100000),[2,3]),((100405488843/250000000000),[2,8]),((1023/1000),[3,9]),((-1023/1000),[8]),((-100405488843/250000000000),[9])]⟩]

def polynomialsRootpmmppmppm : List Polynomial := factorsRootpmmppmppm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppm) : ∀ p ∈ polynomialsRootpmmppmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmppm_sound S hp) (signsRootpmmppmppm_sound S hp) (recordsRootpmmppmppm_sound S hp)
  decide +kernel

def midRootpmmppmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(389799/500000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmppm : Box := [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((37343/250000),(140423/250000)),((40923/250000),(36001/62500)),((595877/1000000),(171459/200000)),((3961/12500),(690713/1000000)),((3022/15625),(11153/20000)),((486509/1000000),(418277/500000)),((356243/500000),1),((1737/15625),(449289/1000000)),((1737/15625),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmppm : List Cut := [
   ⟨4,3,false,(136841/200000)⟩,
   ⟨10,0,false,(839239/1000000)⟩,
   ⟨9,4,false,(154113/250000)⟩,
   ⟨9,5,false,(299769/500000)⟩,
   ⟨11,7,false,(193569/250000)⟩,
   ⟨5,8,false,(156187/250000)⟩,
   ⟨7,9,false,(839239/1000000)⟩,
   ⟨18,9,true,(406557/1000000)⟩,
   ⟨3,8,false,(614069/1000000)⟩,
   ⟨16,4,true,(3607/25000)⟩,
   ⟨14,5,true,(9167/62500)⟩,
   ⟨8,6,true,(562821/1000000)⟩,
   ⟨6,7,false,(757291/1000000)⟩,
   ⟨20,2,false,(839239/1000000)⟩,
   ⟨19,1,false,(839239/1000000)⟩,
   ⟨21,7,false,(701579/1000000)⟩,
   ⟨23,7,false,(173087/250000)⟩,
   ⟨22,11,false,(90193/200000)⟩,
   ⟨24,7,true,(231793/1000000)⟩,
   ⟨25,7,true,(254999/1000000)⟩,
   ⟨26,7,true,(266851/1000000)⟩,
   ⟨27,8,false,(290453/500000)⟩,
   ⟨0,4,false,(591689/1000000)⟩,
   ⟨0,5,false,(594081/1000000)⟩,
   ⟨1,4,true,(37343/250000)⟩,
   ⟨2,7,true,(1263/4000)⟩,
   ⟨13,11,true,(55407/500000)⟩,
   ⟨15,12,true,(55407/500000)⟩,
   ⟨4,3,false,(170109/250000)⟩,
   ⟨10,0,false,(418367/500000)⟩,
   ⟨9,4,false,(290491/500000)⟩,
   ⟨9,5,false,(288497/500000)⟩,
   ⟨7,9,false,(418367/500000)⟩,
   ⟨18,9,true,(435227/1000000)⟩,
   ⟨3,8,false,(579209/1000000)⟩,
   ⟨14,5,true,(74283/500000)⟩,
   ⟨17,5,true,(32699/200000)⟩,
   ⟨12,9,true,(465819/1000000)⟩,
   ⟨8,6,true,(148791/250000)⟩,
   ⟨20,2,false,(418367/500000)⟩,
   ⟨19,1,false,(418367/500000)⟩,
   ⟨23,7,false,(690817/1000000)⟩,
   ⟨22,11,false,(89879/200000)⟩,
   ⟨27,8,false,(563177/1000000)⟩,
   ⟨0,4,false,(286331/500000)⟩,
   ⟨2,7,true,(31681/100000)⟩,
   ⟨13,11,true,(55573/500000)⟩,
   ⟨15,12,true,(55573/500000)⟩,
   ⟨4,3,false,(680179/1000000)⟩,
   ⟨10,0,false,(167313/200000)⟩,
   ⟨9,4,false,(281019/500000)⟩,
   ⟨9,5,false,(576077/1000000)⟩,
   ⟨7,9,false,(167313/200000)⟩,
   ⟨17,5,true,(1023/6250)⟩,
   ⟨12,9,true,(48443/100000)⟩,
   ⟨8,6,true,(74479/125000)⟩,
   ⟨20,2,false,(167313/200000)⟩,
   ⟨19,1,false,(167313/200000)⟩,
   ⟨23,7,false,(690713/1000000)⟩,
   ⟨22,11,false,(449289/1000000)⟩,
   ⟨27,8,false,(279097/500000)⟩,
   ⟨2,7,true,(3961/12500)⟩,
   ⟨13,11,true,(1737/15625)⟩,
   ⟨15,12,true,(1737/15625)⟩,
   ⟨4,3,false,(340081/500000)⟩,
   ⟨10,0,false,(418277/500000)⟩,
   ⟨9,4,false,(561713/1000000)⟩,
   ⟨9,5,false,(36001/62500)⟩,
   ⟨7,9,false,(418277/500000)⟩,
   ⟨17,5,true,(40923/250000)⟩,
   ⟨12,9,true,(486313/1000000)⟩,
   ⟨8,6,true,(595877/1000000)⟩,
   ⟨20,2,false,(418277/500000)⟩,
   ⟨19,1,false,(418277/500000)⟩,
   ⟨27,8,false,(8714/15625)⟩,
   ⟨9,4,false,(140423/250000)⟩,
   ⟨12,9,true,(486493/1000000)⟩,
   ⟨27,8,false,(11153/20000)⟩,
   ⟨12,9,true,(486509/1000000)⟩]

theorem midRootpmmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppm) : midRootpmmppmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppm) : boxRootpmmppmppm.Holds x := by
  have hb := midRootpmmppmppm_sound S hp
  have hf := factorsRootpmmppmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(418367/500000)),((104617/250000),(839239/1000000)),((93/250),(839239/1000000)),((46647/125000),(170109/250000)),((37343/250000),(290491/500000)),((9167/62500),(288497/500000)),((562821/1000000),(171459/200000)),((1263/4000),(173087/250000)),((3022/15625),(290453/500000)),((406557/1000000),(839239/1000000)),((356243/500000),1),((55407/500000),(90193/200000)),((55407/500000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(167313/200000)),((104617/250000),(167313/200000)),((93/250),(167313/200000)),((46647/125000),(680179/1000000)),((37343/250000),(281019/500000)),((1023/6250),(576077/1000000)),((74479/125000),(171459/200000)),((3961/12500),(690713/1000000)),((3022/15625),(279097/500000)),((48443/100000),(167313/200000)),((356243/500000),1),((1737/15625),(449289/1000000)),((1737/15625),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmppm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((37343/250000),(140423/250000)),((40923/250000),(36001/62500)),((595877/1000000),(171459/200000)),((3961/12500),(690713/1000000)),((3022/15625),(11153/20000)),((486509/1000000),(418277/500000)),((356243/500000),1),((1737/15625),(449289/1000000)),((1737/15625),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmppmppm.drop 64).take 15) (by decide +kernel)
  exact b2

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
