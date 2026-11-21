module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmpm

/-! Exact signed and affine deductions for rootpmmpmmpmm. -/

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

def pathRootpmmpmmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) true,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) false]

def inputRootpmmpmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((327541/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(571181/1000000)),((317247/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmm) : inputRootpmmpmmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))) (boxRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmpmm : List SignStep := [
   .box (0,5,9) true (804337597/50000000000),
   .box (0,6,9) true (42310892743/500000000000),
   .box (1,3,5) false (-18689575503/500000000000),
   .box (1,4,5) false (-135835356893/1000000000000),
   .box (3,5,9) false (-149704411089/1000000000000),
   .box (3,7,9) false (3371117681/40000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,7,8) true (17449415969/200000000000),
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,6,7),[],1,Bracket.fact (7,3,1) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (646641822871/1000000000000) .box,
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,4,7) true)]

def tableRootpmmpmmpmm : List SFact := conclusions (initial ++ pathRootpmmpmmpmm) traceRootpmmpmmpmm

theorem signsRootpmmpmmpmm_checked :
    replaySigns inputRootpmmpmmpmm (initial ++ pathRootpmmpmmpmm) traceRootpmmpmmpmm = some tableRootpmmpmmpmm := by decide +kernel

theorem signsRootpmmpmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmm) : AllHold (SFact.Holds V) tableRootpmmpmmpmm :=
  S.stage_signs hp (inputRootpmmpmmpmm_sound S hp) signsRootpmmpmmpmm_checked

def seedsRootpmmpmmpmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,5) false,(119327924339/1000000000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 1,(444837/1000000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨128,true,(71301/250000)⟩ 2,(71301/250000)),
   (.ancestor ⟨137,true,(105499/1000000)⟩ 3,(105499/1000000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.ancestor ⟨148,true,(218287/1000000)⟩ 5,(218287/1000000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 6,(124879/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.ancestor ⟨245,true,(23953/250000)⟩ 7,(23953/250000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.ancestor ⟨249,true,(4741/31250)⟩ 9,(4741/31250)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 10,(123477/1000000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 11,(18341/125000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 12,(113207/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cost (5,7,8) false [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.ancestor ⟨589,true,(78019/500000)⟩ 13,(78019/500000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,5) false .box,(6785269967/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 14,(153/500)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.cap (1,5,8) true .box,(44618076571/62500000000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.ancestor ⟨179,false,(74379/250000)⟩ 15,(74379/250000)),
   (.ancestor ⟨237,false,(681261/1000000)⟩ 16,(681261/1000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000))]

def ancestorsRootpmmpmmpmm : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 143,
   recordAt recordsRootpmmpmmpm 92,
   recordAt recordsRootpmmpmmpm 43,
   recordAt recordsGlobalFinal 137,
   recordAt recordsGlobalFinal 129,
   recordAt recordsGlobalFinal 130,
   recordAt recordsGlobalFinal 118,
   recordAt recordsGlobalFinal 136,
   recordAt recordsRootpmmpmmpm 58,
   recordAt recordsGlobalFinal 132,
   recordAt recordsGlobalFinal 127,
   recordAt recordsGlobalFinal 142,
   recordAt recordsGlobalFinal 125,
   recordAt recordsRootpmmpmmpm 55,
   recordAt recordsRootpmmpmmpm 41,
   recordAt recordsRootpmmpmmpm 52]

theorem seedsRootpmmpmmpmm_checked :
    (seedsRootpmmpmmpmm.all (fun (b,v) => b.check inputRootpmmpmmpmm tableRootpmmpmmpmm ancestorsRootpmmpmmpmm v)) = true := by decide +kernel

theorem ancestorsRootpmmpmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmm) : RecordsHold A ancestorsRootpmmpmmpmm := by
  intro i hi
  have h : i < 17 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 143
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 92
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 43
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 129
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 130
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 118
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 58
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 127
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 142
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 125
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 55
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 41
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmm) (by decide +kernel) hp)) 52

def stepsRootpmmpmmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [23,4,7],⟨23,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [6,7,4,8,48],⟨59,true,(98529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [24,16,38,10,58],⟨136,true,(5457/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 9)) [10,42,26,19,17,31,52],⟨357,true,(157587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 6 7)) [13,42,20,33,14,40,56],⟨267,true,(953/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 7 8)) [14,43,21,33,15,42,56],⟨278,true,(54309/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [24,50,62],⟨126,false,(33881/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [64,14,20],⟨126,true,(2813/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [65,14,21],⟨128,true,(147309/500000)⟩⟩,
   ⟨.support (.pentagon (0,4,3,8,2) false) [3,49],⟨48,true,(123331/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [60],⟨12,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [44,12,4,1,69,18,28],⟨458,true,(18399/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,8,false⟩) [46,20,9,2,5,68,34],⟨278,true,(5893/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,1,3,true⟩) [66,64,20,14,10,62],⟨137,true,(110227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,0,2,true⟩) [51,72,21,14,44,49],⟨27,false,(318623/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,2,3,true⟩) [51,72,21,14,50,25],⟨237,false,(655547/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,8),7,3,5,false⟩) [55,41,21,19,54,37],⟨357,false,(557599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,0,1,false⟩) [56,42,22,19,45,47],⟨17,false,(411079/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,4,false⟩) [56,42,22,19,11,27,29],⟨247,true,(160959/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [56,42,22,19,67,30,35],⟨267,true,(129217/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,8,false⟩) [56,42,22,19,68,32,36],⟨278,true,(142113/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,3,true⟩) [75,38,79,24,10,73],⟨136,true,(28523/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [59,39,35,24,31,63,42],⟨567,true,(100011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [50,24,81],⟨126,false,(168167/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [79,14,20],⟨126,true,(315217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [80,14,21],⟨128,true,(328113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [19,20,82],⟨156,true,(286011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [10,20,14,81,83],⟨137,true,(111723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [24,87,38,10,75],⟨136,true,(1786/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [24,50,88],⟨126,false,(84057/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,1,3,true⟩) [89,79,20,14,10,88],⟨137,true,(111787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [56,42,22,19,84,30,35],⟨267,true,(135741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,8,false⟩) [56,42,22,19,85,32,36],⟨278,true,(37139/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,3,true⟩) [75,38,91,24,10,90],⟨136,true,(114313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [50,24,93],⟨126,false,(672447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [91,14,20],⟨126,true,(321741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [92,14,21],⟨128,true,(83639/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [10,20,14,93,94],⟨137,true,(11179/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [24,97,38,10,75],⟨136,true,(57157/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [56,42,22,19,95,30,35],⟨267,true,(34249/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,8,false⟩) [56,42,22,19,96,32,36],⟨278,true,(29959/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [99,14,20],⟨126,true,(80749/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [100,14,21],⟨128,true,(67159/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [56,42,22,19,101,30,35],⟨267,true,(137237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,8,false⟩) [56,42,22,19,102,32,36],⟨278,true,(150033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [103,14,20],⟨126,true,(323237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [104,14,21],⟨128,true,(336033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [56,42,22,19,105,30,35],⟨267,true,(34321/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,8,false⟩) [56,42,22,19,106,32,36],⟨278,true,(150079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [107,14,20],⟨126,true,(80821/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [108,14,21],⟨128,true,(336079/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [56,42,22,19,109,30,35],⟨267,true,(137293/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,8,false⟩) [56,42,22,19,110,32,36],⟨278,true,(18761/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [111,14,20],⟨126,true,(323293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [112,14,21],⟨128,true,(42011/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [56,42,22,19,113,30,35],⟨267,true,(68647/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,8,false⟩) [56,42,22,19,114,32,36],⟨278,true,(150089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [115,14,20],⟨126,true,(161647/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [116,14,21],⟨128,true,(336089/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [56,42,22,19,117,30,35],⟨267,true,(27459/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,8,false⟩) [56,42,22,19,118,32,36],⟨278,true,(15009/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [119,14,20],⟨126,true,(64659/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [120,14,21],⟨128,true,(33609/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [24,119,38],⟨237,true,(64659/200000)⟩⟩]

def recordsRootpmmpmmpmm : Array Endpoint := recordsThrough seedsRootpmmpmmpmm stepsRootpmmpmmpmm 64

theorem recordsRootpmmpmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmm) : RecordsHold A recordsRootpmmpmmpmm := by
  have hsigns := signsRootpmmpmmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmpmm_sound S hp) (ancestorsRootpmmpmmpmm_sound S hp) seedsRootpmmpmmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmpmm stepsRootpmmpmmpmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmpmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmpmm stepsRootpmmpmmpmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmmpmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmpmm stepsRootpmmpmmpmm 64) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmmpmm.drop 48).take 16) (by decide +kernel)
  exact h2

def factorsRootpmmpmmpmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(1,2,3),6,0,1,true⟩,50,24,98,121,0,70,0⟩,[((-64659/200000),[0]),((-57157/500000),[0,1]),((219939895383/250000000000),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,50,24,98,121,70,0,60⟩,[((-93/1000),[0,1]),((-64659/200000),[1,2]),((219939895383/250000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,5,9),7,0,2,false⟩,56,42,22,19,70,4,6⟩,[((-3803991694779/200000000000000),[]),((-93/1000),[0,1]),((-93/1000),[1,5]),((96703136503/200000000000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (3,6,7) false 38,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,6) false 98,[((-57157/500000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,5,6) true 86,[((-286011/1000000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (5,7,9) false 42,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩]

def polynomialsRootpmmpmmpmm : List Polynomial := factorsRootpmmpmmpmm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmm) : ∀ p ∈ polynomialsRootpmmpmmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmpmm_sound S hp) (signsRootpmmpmmpmm_sound S hp) (recordsRootpmmpmmpmm_sound S hp)
  decide +kernel

def midRootpmmpmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((327541/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(571181/1000000)),((317247/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((84371/200000),(171459/200000)),((2819/12500),(738899/1000000)),((3022/15625),(561747/1000000)),((327399/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmpmm : List Cut := [
   ⟨4,7,false,(382723/500000)⟩,
   ⟨3,7,false,(738899/1000000)⟩,
   ⟨5,6,true,(92323/250000)⟩,
   ⟨0,6,true,(84371/200000)⟩,
   ⟨1,7,true,(2819/12500)⟩,
   ⟨2,9,true,(327399/1000000)⟩,
   ⟨6,8,false,(561747/1000000)⟩]

theorem midRootpmmpmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmm) : midRootpmmpmmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmm) : boxRootpmmpmmpmm.Holds x := by
  have hb := midRootpmmpmmpmm_sound S hp
  have hf := factorsRootpmmpmmpmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((84371/200000),(171459/200000)),((2819/12500),(738899/1000000)),((3022/15625),(561747/1000000)),((327399/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmpmm.drop 0).take 7) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
