module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmppmpm

/-! Exact signed and affine deductions for rootpmppmpmm. -/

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

def pathRootpmppmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) true,Bracket.fact (6,8,9) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,7) false]

def inputRootpmppmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(171459/200000)),((28147/50000),(430813/500000)),((3022/15625),(672629/1000000)),((317247/1000000),(148089/200000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmm) : inputRootpmppmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmppmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmm) (by decide +kernel) hp))) (boxRootpmppmpm_sound S (scope_sound (earlier := pathRootpmppmpm) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmppmpmm : List SignStep := [
   .box (0,5,9) true (2252580449/125000000000),
   .box (1,3,5) false (-16566575503/500000000000),
   .box (1,4,5) false (-134250851597/1000000000000),
   .box (1,5,6) true (60480978237/1000000000000),
   .box (3,5,9) false (-147392302741/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,6),[],2,Bracket.fact (5,6,2) false⟩,
   .extreme 8 3 true ⟨(1,5,6),[],3,Bracket.fact (5,6,3) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) true⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],0,Bracket.fact (7,9,0) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(5,6,9),[],8,Bracket.fact (5,6,8) false⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (130235242071/200000000000) .box,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmppmpmm : List SFact := conclusions (initial ++ pathRootpmppmpmm) traceRootpmppmpmm

theorem signsRootpmppmpmm_checked :
    replaySigns inputRootpmppmpmm (initial ++ pathRootpmppmpmm) traceRootpmppmpmm = some tableRootpmppmpmm := by decide +kernel

theorem signsRootpmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmm) : AllHold (SFact.Holds V) tableRootpmppmpmm :=
  S.stage_signs hp (inputRootpmppmpmm_sound S hp) signsRootpmppmpmm_checked

def seedsRootpmppmpmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [5,7],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.cost (0,3,4) true [6,7],(347/500)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,4,6) false [7],(279/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 0,(7339/40000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [7],(279/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 1,(37697/250000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 2,(124879/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [6],(279/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.ancestor ⟨459,true,(119389/1000000)⟩ 4,(119389/1000000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,3,4) true .box,(103460794397/125000000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.cap (3,4,7) true .box,(6559078403/12500000000))]

def ancestorsRootpmppmpmm : Array Endpoint := #[
   recordAt recordsGlobalFinal 123,
   recordAt recordsGlobalFinal 126,
   recordAt recordsGlobalFinal 130,
   recordAt recordsGlobalFinal 136,
   recordAt recordsGlobalFinal 139]

theorem seedsRootpmppmpmm_checked :
    (seedsRootpmppmpmm.all (fun (b,v) => b.check inputRootpmppmpmm tableRootpmppmpmm ancestorsRootpmppmpmm v)) = true := by decide +kernel

theorem ancestorsRootpmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmm) : RecordsHold A ancestorsRootpmppmpmm := by
  intro i hi
  have h : i < 5 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmm) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmm) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmm) (by decide +kernel) hp)) 130
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmm) (by decide +kernel) hp)) 139

def stepsRootpmppmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [25,4,9],⟨23,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [41,30,10],⟨36,false,(455687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [41,31,11],⟨37,false,(455687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [30,0,20,8,44],⟨36,true,(42873/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,1,19,10,41],⟨146,true,(58097/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [27,8,32,3,43],⟨234,true,(154041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [30,41,49],⟨46,false,(260161/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,50],⟨134,true,(151097/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [3],⟨13,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [53],⟨123,false,(348903/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [51],⟨124,false,(845959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,9⟩)) [8,2,12,54,42],⟨14,true,(201719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [8,13,49,11,52],⟨37,true,(162357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,21,46,55],⟨38,true,(15967/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [30,54,20,8,44],⟨36,true,(60861/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [35,54,20,59,47],⟨138,true,(174223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,53,10,41],⟨146,true,(12453/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,59,24,46,17,58,39],⟨278,true,(10123/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 5 9)) [37,54,23,8,22,9,42],⟨145,true,(82027/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [20,47,54],⟨16,true,(331313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [30,41,60],⟨46,false,(491243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [11,66,13],⟨467,false,(305243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [63,16,24],⟨128,true,(28723/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,62],⟨134,true,(31053/100000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [69],⟨123,false,(68947/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [8,13,60,11,66],⟨37,true,(2773/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,61,46,70],⟨38,true,(172167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [35,54,20,72,47],⟨138,true,(176773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,69,10,41],⟨146,true,(6367/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,72,24,46,68,71,39],⟨278,true,(21801/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [75,16,24],⟨128,true,(59001/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,74],⟨134,true,(15667/50000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [77],⟨123,false,(34333/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,73,46,78],⟨38,true,(87013/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [35,54,20,79,47],⟨138,true,(177153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,77,10,41],⟨146,true,(128287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,79,24,46,76,71,39],⟨278,true,(11077/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [82,16,24],⟨128,true,(29677/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,81],⟨134,true,(314287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [84],⟨123,false,(685713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,80,46,85],⟨38,true,(174439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [35,54,20,86,47],⟨138,true,(177237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,84,10,41],⟨146,true,(64303/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,86,24,46,83,71,39],⟨278,true,(11117/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [89,16,24],⟨128,true,(29717/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,88],⟨134,true,(157303/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [91],⟨123,false,(342697/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,87,46,92],⟨38,true,(87279/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [35,54,20,93,47],⟨138,true,(177261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,91,10,41],⟨146,true,(64357/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,93,24,46,90,71,39],⟨278,true,(111263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [96,16,24],⟨128,true,(297263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,95],⟨134,true,(157357/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [98],⟨123,false,(342643/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,94,46,99],⟨38,true,(43649/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [35,54,20,100,47],⟨138,true,(177269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,98,10,41],⟨146,true,(103/800)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,100,24,46,97,71,39],⟨278,true,(55643/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 7 8)) [36,57,24,8,101,11,43],⟨137,true,(103887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [103,16,24],⟨128,true,(148643/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,102],⟨134,true,(1259/4000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [106],⟨123,false,(2741/4000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [14,22,18,106,56],⟨139,true,(19431/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,101,46,107],⟨38,true,(174609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [35,54,20,109,47],⟨138,true,(22159/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,106,10,41],⟨146,true,(64381/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,109,24,46,105,71,39],⟨278,true,(27823/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 3 7)) [46,24,71,105,5,110,40],⟨237,true,(37263/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [8,29,33,5,12,113,42],⟨247,true,(123883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [54,38,108,11,2,31,42],⟨147,true,(110331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [112,16,24],⟨128,true,(74323/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,111],⟨134,true,(157381/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [117],⟨123,false,(342619/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,110,46,118],⟨38,true,(174613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [35,54,20,119,47],⟨138,true,(177273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,117,10,41],⟨146,true,(64383/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,119,24,46,116,71,39],⟨278,true,(111293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [122,16,24],⟨128,true,(297293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,121],⟨134,true,(157383/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [124],⟨123,false,(342617/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [26,54,120,46,125],⟨38,true,(34923/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,6⟩)) [30,57,124,10,41],⟨146,true,(2012/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [16,126,24,46,123,71,39],⟨278,true,(55647/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 8)) [26,115,120,114,123,31,125],⟨478,true,(168069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [125,46,54],⟨12,true,(63929/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [128,16,24],⟨128,true,(148647/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [30,20,127],⟨134,true,(19673/62500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [132],⟨123,false,(42827/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [133,16,104],⟨237,false,(97669/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [16,54,104,130,133],⟨17,true,(2853/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 3 8)) [26,135,120,5,131,71,133],⟨78,true,(168537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [133,46,54],⟨12,true,(319647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [16,54,104,137,133],⟨17,true,(142651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,7,8))) [24,138,136],⟨18,true,(101047/250000)⟩⟩]

def recordsRootpmppmpmm : Array Endpoint := recordsThrough seedsRootpmppmpmm stepsRootpmppmpmm 94

theorem recordsRootpmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmm) : RecordsHold A recordsRootpmppmpmm := by
  have hsigns := signsRootpmppmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmppmpmm_sound S hp) (ancestorsRootpmppmpmm_sound S hp) seedsRootpmppmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmppmpmm stepsRootpmppmpmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmppmpmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmppmpmm stepsRootpmppmpmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmppmpmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmppmpmm stepsRootpmppmpmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmppmpmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmppmpmm stepsRootpmppmpmm 94) :=
    S.run_area hsigns h2 (ss := (stepsRootpmppmpmm.drop 72).take 22) (by decide +kernel)
  exact h3

def factorsRootpmppmpmm : List PhysicalFactor := [
   ⟨.quadArea (0,8,3,1) true (.original (.scalar 40)) [7] 126 139 54 120,[((-3528864381/50000000000),[]),((173723/200000),[0]),((-173723/200000),[0,10]),((10997/12500),[2,10]),((-10997/12500),[11])]⟩,
   ⟨.endpoint (2,3,7) true 134,[((97669/200000),[]),((-1),[1,2]),(1,[1,9]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (4,6,7) false 67,[((305243/1000000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,3) true 133,[((42827/62500),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,3,7) true 48,[((455687/1000000),[]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (2,3,8) false 26,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 29,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,8) false 28,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (3,4,6) true 30,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) true 34,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (3,6,8) true 35,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,7) true 16,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,5) false 15,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,4) true 132,[((42827/62500),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,6) true 20,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,5) false 64,[((-82027/500000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,7,8) true 24,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (0,2,4) true 3,[((-347/500),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 5,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 7,[((-347/500),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 4,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,4) true 8,[((153/500),[]),((-1),[2,3])]⟩,
   ⟨.endpoint (0,3,5) false 9,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,7) false 11,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,6) false 10,[((-279/1000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,3) false 54,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,6) false 65,[((-331313/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,6,7) true 13,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,2,8,3) [7] false) true,[((-449/1000),[]),(1,[0]),((-1),[0,1]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,5,2,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[1,5]),(1,[1,13])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.spread (0,2,3,1) 5 7 0 3 true (1457/250),[((-135501/250000),[]),(1,[0]),(1,[1,2]),((-1),[2,4]),(1,[2,8]),(1,[5]),((-1),[9])]⟩,
   ⟨.spread (0,2,6,1) 5 7 2 1 true (1457/250),[((-135501/250000),[]),((-1),[0,4]),(1,[0,6]),(1,[0,8]),((-1),[1,5]),(1,[1,7]),(1,[1,9])]⟩,
   ⟨.quadSupport (7,3,4,1) false (.original (.scalar 45)) [6] (.opposite [] [6] (149/20)),[((-2101546597/12500000000),[0]),((13857/20000),[0,3]),((-6559078403/12500000000),[0,8]),((-2101546597/12500000000),[2,8]),((-13857/20000),[3,9]),((13857/20000),[8]),((2101546597/12500000000),[9])]⟩,
   ⟨.quadSupport (4,7,8,3) true (.original (.scalar 45)) [6] (.standard 0),[((-2697/5000),[2,8]),((2697/5000),[2,10]),((-183421597/12500000000),[3,9]),((183421597/12500000000),[3,11]),((183421597/12500000000),[8]),((6559078403/12500000000),[8,11]),((2697/5000),[9]),((-6559078403/12500000000),[9,10]),((-183421597/12500000000),[10]),((-2697/5000),[11])]⟩]

def polynomialsRootpmppmpmm : List Polynomial := factorsRootpmppmpmm.map PhysicalFactor.polynomial

theorem factorsRootpmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmm) : ∀ p ∈ polynomialsRootpmppmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmppmpmm_sound S hp) (signsRootpmppmpmm_sound S hp) (recordsRootpmppmpmm_sound S hp)
  decide +kernel

def midRootpmppmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(171459/200000)),((28147/50000),(430813/500000)),((3022/15625),(672629/1000000)),((317247/1000000),(148089/200000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmppmpmm : Box := [((347/500),(828141/1000000)),((347/500),(828141/1000000)),((234147/500000),(170147/250000)),((208109/500000),(163359/250000)),((150823/500000),(120709/200000)),((112297/1000000),(158883/500000)),((263013/500000),(171459/200000)),((593503/1000000),(430813/500000)),((11661/50000),(573897/1000000)),((336891/1000000),(629849/1000000)),((881129/1000000),1),((112297/1000000),(376667/1000000)),((112297/1000000),(69903/200000)),((55557/62500),1)]

def cutsRootpmppmpmm : List Cut := [
   ⟨18,1,true,(347/500)⟩,
   ⟨23,2,false,(819989/1000000)⟩,
   ⟨23,3,false,(331349/500000)⟩,
   ⟨27,0,true,(347/500)⟩,
   ⟨5,1,false,(27181/31250)⟩,
   ⟨5,10,true,(846879/1000000)⟩,
   ⟨5,11,false,(129017/250000)⟩,
   ⟨3,2,false,(8549/12500)⟩,
   ⟨13,2,false,(68077/100000)⟩,
   ⟨15,0,false,(833031/1000000)⟩,
   ⟨15,3,true,(409631/1000000)⟩,
   ⟨15,12,false,(358777/1000000)⟩,
   ⟨15,13,true,(441573/500000)⟩,
   ⟨22,5,true,(53461/500000)⟩,
   ⟨29,6,true,(397719/1000000)⟩,
   ⟨19,9,true,(160383/500000)⟩,
   ⟨6,8,false,(153219/250000)⟩,
   ⟨14,7,true,(146973/250000)⟩,
   ⟨17,9,false,(84841/125000)⟩,
   ⟨24,4,true,(29367/100000)⟩,
   ⟨24,5,false,(327043/1000000)⟩,
   ⟨25,8,true,(44879/200000)⟩,
   ⟨26,6,true,(259909/500000)⟩,
   ⟨31,1,false,(833031/1000000)⟩,
   ⟨32,2,true,(14583/31250)⟩,
   ⟨36,11,false,(228123/500000)⟩,
   ⟨20,11,true,(2791/25000)⟩,
   ⟨23,3,false,(65573/100000)⟩,
   ⟨28,12,true,(2791/25000)⟩,
   ⟨5,10,true,(880791/1000000)⟩,
   ⟨5,11,false,(376849/1000000)⟩,
   ⟨13,2,false,(680629/1000000)⟩,
   ⟨15,0,false,(829073/1000000)⟩,
   ⟨15,3,true,(415561/1000000)⟩,
   ⟨15,12,false,(351809/1000000)⟩,
   ⟨15,13,true,(221981/250000)⟩,
   ⟨22,5,true,(2791/25000)⟩,
   ⟨12,4,false,(121737/200000)⟩,
   ⟨19,9,true,(334921/1000000)⟩,
   ⟨6,8,false,(28943/50000)⟩,
   ⟨14,7,true,(592099/1000000)⟩,
   ⟨17,9,false,(634597/1000000)⟩,
   ⟨24,4,true,(300663/1000000)⟩,
   ⟨24,5,false,(321289/1000000)⟩,
   ⟨25,8,true,(11609/50000)⟩,
   ⟨26,6,true,(525053/1000000)⟩,
   ⟨31,1,false,(829073/1000000)⟩,
   ⟨32,2,true,(234041/500000)⟩,
   ⟨20,11,true,(112173/1000000)⟩,
   ⟨23,3,false,(163433/250000)⟩,
   ⟨28,12,true,(112173/1000000)⟩,
   ⟨5,10,true,(881069/1000000)⟩,
   ⟨5,11,false,(94177/250000)⟩,
   ⟨13,2,false,(170147/250000)⟩,
   ⟨15,0,false,(414137/500000)⟩,
   ⟨15,3,true,(208047/500000)⟩,
   ⟨15,12,false,(349811/1000000)⟩,
   ⟨15,13,true,(444383/500000)⟩,
   ⟨22,5,true,(112173/1000000)⟩,
   ⟨12,4,false,(604511/1000000)⟩,
   ⟨19,9,true,(8413/25000)⟩,
   ⟨6,8,false,(71849/125000)⟩,
   ⟨14,7,true,(593321/1000000)⟩,
   ⟨17,9,false,(63043/100000)⟩,
   ⟨24,4,true,(37683/125000)⟩,
   ⟨24,5,false,(318423/1000000)⟩,
   ⟨25,8,true,(233023/1000000)⟩,
   ⟨26,6,true,(525877/1000000)⟩,
   ⟨31,1,false,(414137/500000)⟩,
   ⟨32,2,true,(468263/1000000)⟩,
   ⟨20,11,true,(112281/1000000)⟩,
   ⟨23,3,false,(653479/1000000)⟩,
   ⟨28,12,true,(112281/1000000)⟩,
   ⟨5,10,true,(881129/1000000)⟩,
   ⟨5,11,false,(376667/1000000)⟩,
   ⟨15,0,false,(2588/3125)⟩,
   ⟨15,3,true,(208101/500000)⟩,
   ⟨15,12,false,(174779/500000)⟩,
   ⟨15,13,true,(222223/250000)⟩,
   ⟨22,5,true,(112281/1000000)⟩,
   ⟨12,4,false,(603681/1000000)⟩,
   ⟨19,9,true,(67369/200000)⟩,
   ⟨6,8,false,(574021/1000000)⟩,
   ⟨14,7,true,(148369/250000)⟩,
   ⟨17,9,false,(9843/15625)⟩,
   ⟨24,4,true,(301623/1000000)⟩,
   ⟨24,5,false,(317859/1000000)⟩,
   ⟨25,8,true,(46639/200000)⟩,
   ⟨26,6,true,(105201/200000)⟩,
   ⟨31,1,false,(2588/3125)⟩,
   ⟨32,2,true,(234147/500000)⟩,
   ⟨20,11,true,(112297/1000000)⟩,
   ⟨23,3,false,(163359/250000)⟩,
   ⟨28,12,true,(112297/1000000)⟩,
   ⟨15,0,false,(828141/1000000)⟩,
   ⟨15,3,true,(208109/500000)⟩,
   ⟨15,12,false,(69903/200000)⟩,
   ⟨15,13,true,(55557/62500)⟩,
   ⟨22,5,true,(112297/1000000)⟩,
   ⟨12,4,false,(603561/1000000)⟩,
   ⟨19,9,true,(336891/1000000)⟩,
   ⟨6,8,false,(573909/1000000)⟩,
   ⟨14,7,true,(593503/1000000)⟩,
   ⟨17,9,false,(31493/50000)⟩,
   ⟨24,4,true,(150823/500000)⟩,
   ⟨24,5,false,(317777/1000000)⟩,
   ⟨25,8,true,(11661/50000)⟩,
   ⟨26,6,true,(263013/500000)⟩,
   ⟨31,1,false,(828141/1000000)⟩,
   ⟨12,4,false,(120709/200000)⟩,
   ⟨6,8,false,(573897/1000000)⟩,
   ⟨17,9,false,(629849/1000000)⟩,
   ⟨24,5,false,(158883/500000)⟩]

theorem midRootpmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmm) : midRootpmppmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmppmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmppmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmm) : boxRootpmppmpmm.Holds x := by
  have hb := midRootpmppmpmm_sound S hp
  have hf := factorsRootpmppmpmm_sound S hp
  have b0 : Box.Holds [((347/500),(833031/1000000)),((347/500),(833031/1000000)),((14583/31250),(680629/1000000)),((409631/1000000),(65573/100000)),((29367/100000),(617011/1000000)),((53461/500000),(327043/1000000)),((259909/500000),(171459/200000)),((146973/250000),(430813/500000)),((44879/200000),(153219/250000)),((160383/500000),(84841/125000)),((880791/1000000),1),((2791/25000),(376849/1000000)),((2791/25000),(358777/1000000)),((441573/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmppmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(414137/500000)),((347/500),(829073/1000000)),((234041/500000),(170147/250000)),((208047/500000),(163433/250000)),((300663/1000000),(604511/1000000)),((112173/1000000),(321289/1000000)),((525053/1000000),(171459/200000)),((593321/1000000),(430813/500000)),((11609/50000),(71849/125000)),((8413/25000),(63043/100000)),((881069/1000000),1),((112173/1000000),(94177/250000)),((112173/1000000),(349811/1000000)),((444383/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmppmpmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((347/500),(828141/1000000)),((347/500),(2588/3125)),((234147/500000),(170147/250000)),((208109/500000),(163359/250000)),((301623/1000000),(603681/1000000)),((112281/1000000),(317859/1000000)),((105201/200000),(171459/200000)),((148369/250000),(430813/500000)),((46639/200000),(574021/1000000)),((67369/200000),(9843/15625)),((881129/1000000),1),((112297/1000000),(376667/1000000)),((112297/1000000),(174779/500000)),((222223/250000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmppmpmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((347/500),(828141/1000000)),((347/500),(828141/1000000)),((234147/500000),(170147/250000)),((208109/500000),(163359/250000)),((150823/500000),(120709/200000)),((112297/1000000),(158883/500000)),((263013/500000),(171459/200000)),((593503/1000000),(430813/500000)),((11661/50000),(573897/1000000)),((336891/1000000),(629849/1000000)),((881129/1000000),1),((112297/1000000),(376667/1000000)),((112297/1000000),(69903/200000)),((55557/62500),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmppmpmm.drop 96).take 17) (by decide +kernel)
  exact b3

def combinationRootpmppmpmm : Combination := ⟨[.coordinate 3 true,.coordinate 13 false,.coordinate 12 true,.coordinate 10 false,.coordinate 0 true,.coordinate 1 true,.coordinate 1 false,.coordinate 4 false,.coordinate 11 false,.coordinate 2 true,.coordinate 4 true,.coordinate 6 true,.coordinate 7 true,.coordinate 3 false,.coordinate 8 true,.coordinate 2 false,.coordinate 6 false,.coordinate 7 false,.coordinate 5 true,.coordinate 8 false,.coordinate 11 true,.physical 31,.coordinate 9 false,.coordinate 0 false,.coordinate 9 true,.coordinate 12 false,.coordinate 5 false,.physical 21,.physical 23,.coordinate 10 true,.physical 5,.coordinate 13 true,.physical 15,.physical 22,.physical 7,.physical 10,.physical 8,.physical 11,.physical 1,.physical 30,.physical 6,.physical 14,.physical 17,.physical 24,.physical 25,.physical 16,.physical 4,.physical 26,.physical 9,.physical 2,.physical 37,.physical 38,.physical 0,.physical 32,.physical 33,.physical 34,.physical 39,.physical 35,.physical 40,.physical 36],
   [(18,[0,1]),
    (1,[2,3]),
    (100,[4,5,6]),
    (14,[4,5,7]),
    (54,[4,5,8]),
    (25,[3,4,9]),
    (32,[3,4,10]),
    (45,[3,4,11]),
    (7,[4,12,13]),
    (1,[4,13,14]),
    (47,[3,4,14]),
    (65,[4,13,15]),
    (51,[4,13,16]),
    (48,[3,4,17]),
    (22,[5,5,8]),
    (28,[5,9,15]),
    (48,[0,5,8]),
    (19,[5,8,10]),
    (57,[5,13,18]),
    (10,[5,8,11]),
    (21,[5,12,19]),
    (36,[5,14,17]),
    (16,[5,8,14]),
    (19,[1,5,14]),
    (20,[5,13,20]),
    (1,[1,2,5]),
    (1,[5,15,21]),
    (7,[5,13,22]),
    (34,[5,8,22]),
    (7,[9,9,16]),
    (16,[9,9,19]),
    (32,[0,3,9]),
    (8,[0,1,9]),
    (9,[9,10,23]),
    (29,[3,9,10]),
    (13,[9,12,19]),
    (28,[3,9,15]),
    (10,[7,9,21]),
    (60,[0,3,18]),
    (2,[0,1,11]),
    (43,[0,3,12]),
    (8,[0,3,24]),
    (16,[0,1,20]),
    (1,[0,1,2]),
    (60,[0,3,23]),
    (3,[0,1,6]),
    (1,[0,1,19]),
    (14,[10,21,23]),
    (21,[11,20,23]),
    (2,[2,11,23]),
    (1,[1,3,11]),
    (16,[12,14,23]),
    (20,[12,13,24]),
    (1,[2,3,12]),
    (1,[12,13,25]),
    (61,[12,13,21]),
    (24,[8,14,23]),
    (20,[3,14,17]),
    (7,[1,3,14]),
    (61,[13,20,24]),
    (7,[2,3,24]),
    (3,[1,3,24]),
    (11,[19,20,23]),
    (10,[16,20,21]),
    (1,[2,2,22]),
    (1,[2,2,8]),
    (9,[2,23,23]),
    (2,[2,3,23]),
    (1,[1,2,19]),
    (1,[1,2,3]),
    (6,[7,23,23]),
    (10,[3,15,23]),
    (10,[13,21,23]),
    (29,[3,7,23]),
    (19,[3,23,26]),
    (6,[1,19,23]),
    (10,[1,3,23]),
    (2,[1,6,19]),
    (56,[3,6,22]),
    (3,[1,6,22]),
    (5,[1,3,6]),
    (49,[13,15,16]),
    (4,[13,15,21]),
    (16,[3,15,22]),
    (8,[1,3,15]),
    (16,[8,13,21]),
    (20,[3,16,22]),
    (3,[1,8,19]),
    (6,[21,27]),
    (33,[4,28]),
    (40,[10,28]),
    (28,[12,28]),
    (1,[28,29]),
    (23,[15,28]),
    (7,[19,28]),
    (30,[30]),
    (42,[5,30]),
    (57,[0,30]),
    (26,[14,30]),
    (13,[29,30]),
    (19,[30,31]),
    (28,[15,30]),
    (2,[11,32]),
    (1,[14,32]),
    (16,[20,32]),
    (2,[6,32]),
    (10,[21,32]),
    (26,[33]),
    (57,[0,33]),
    (84,[6,33]),
    (32,[15,33]),
    (61,[8,33]),
    (19,[21,34]),
    (3,[35]),
    (32,[4,35]),
    (16,[24,35]),
    (1,[25,35]),
    (83,[36]),
    (32,[4,36]),
    (23,[9,36]),
    (29,[24,36]),
    (51,[29,36]),
    (61,[6,36]),
    (1,[25,36]),
    (69,[37]),
    (2,[0,37]),
    (54,[29,37]),
    (7,[31,37]),
    (100,[6,37]),
    (1,[15,37]),
    (34,[8,37]),
    (9,[25,37]),
    (3,[1,38]),
    (38,[39]),
    (28,[29,39]),
    (66,[6,39]),
    (29,[15,39]),
    (16,[8,39]),
    (9,[0,40]),
    (1,[2,40]),
    (21,[6,40]),
    (52,[41]),
    (51,[29,41]),
    (51,[6,41]),
    (50,[13,41]),
    (86,[42]),
    (5,[31,42]),
    (9,[6,42]),
    (16,[17,42]),
    (7,[25,42]),
    (12,[43]),
    (19,[4,43]),
    (40,[0,43]),
    (12,[6,43]),
    (22,[15,43]),
    (29,[8,43]),
    (49,[12,44]),
    (9,[2,44]),
    (6,[31,44]),
    (29,[15,44]),
    (61,[8,44]),
    (60,[3,45]),
    (4,[3,46]),
    (36,[23,47]),
    (5,[15,47]),
    (39,[22,47]),
    (9,[5,48]),
    (16,[9,48]),
    (8,[3,49]),
    (29,[3,50]),
    (7,[3,51]),
    (2,[1,52]),
    (26,[0,53]),
    (13,[3,54]),
    (15,[55]),
    (5,[29,55]),
    (19,[23,55]),
    (19,[8,55]),
    (8,[1,56]),
    (8,[1,57]),
    (3,[1,58]),
    (20,[59]),
    (4,[4,59]),
    (1,[11,59]),
    (7,[14,59]),
    (1,[2,59])]⟩

theorem terminalRootpmppmpmm_checked : combinationRootpmppmpmm.check polynomialsRootpmppmpmm boxRootpmppmpmm = true := by decide +kernel

theorem caseRootpmppmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmppmpmm) : False :=
  Combination.false_of_check (boxRootpmppmpmm_sound S hp) (factorsRootpmppmpmm_sound S hp) terminalRootpmppmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
