module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmpm

/-! Exact signed and affine deductions for rootppppmpmp. -/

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

def pathRootppppmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true]

def inputRootppppmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(276637/500000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmp) : inputRootppppmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmp) (by decide +kernel) hp))) (boxRootppppmpm_sound S (scope_sound (earlier := pathRootppppmpm) (later := pathRootppppmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmpmp : List SignStep := [
   .box (0,7,9) true (11597223463/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (28550182143/500000000000),
   .box (3,5,9) false (-1619897097/500000000000),
   .box (4,5,8) true (6331949667/250000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,1,4,5,6⟩ (Bracket.fact (7,4,5) true)]

def tableRootppppmpmp : List SFact := conclusions (initial ++ pathRootppppmpmp) traceRootppppmpmp

theorem signsRootppppmpmp_checked :
    replaySigns inputRootppppmpmp (initial ++ pathRootppppmpmp) traceRootppppmpmp = some tableRootppppmpmp := by decide +kernel

theorem signsRootppppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmp) : AllHold (SFact.Holds V) tableRootppppmpmp :=
  S.stage_signs hp (inputRootppppmpmp_sound S hp) signsRootppppmpmp_checked

def seedsRootppppmpmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨37,true,(28797/250000)⟩ 0,(28797/250000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 2,(148193/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 4,(121673/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 5,(12089/15625)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 6,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,4,5) true .box,(91063329603/125000000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000))]

def ancestorsRootppppmpmp : Array Endpoint := #[
   recordAt recordsRootppppmpm 9,
   recordAt recordsGlobalFinal 124,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 137,
   recordAt recordsGlobalFinal 133,
   recordAt recordsGlobalFinal 120,
   recordAt recordsRootppppmpm 10]

theorem seedsRootppppmpmp_checked :
    (seedsRootppppmpmp.all (fun (b,v) => b.check inputRootppppmpmp tableRootppppmpmp ancestorsRootppppmpmp v)) = true := by decide +kernel

theorem ancestorsRootppppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmp) : RecordsHold A ancestorsRootppppmpmp := by
  intro i hi
  have h : i < 7 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmpm_sound S (scope_sound (earlier := pathRootppppmpm) (later := pathRootppppmpmp) (by decide +kernel) hp)) 9
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmp) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmp) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmp) (by decide +kernel) hp)) 133
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmp) (by decide +kernel) hp)) 120
  · exact S.area_record (recordsRootppppmpm_sound S (scope_sound (earlier := pathRootppppmpm) (later := pathRootppppmpmp) (by decide +kernel) hp)) 10

def stepsRootppppmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [29,6,8],⟨34,true,(75297/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [41,29,8],⟨37,false,(675179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [29,1,16,50,44],⟨37,true,(6331/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 4)) [1,34,14,9,2,31,41],⟨167,true,(108457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [29,52,8],⟨34,true,(15631/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [26,12,53],⟨127,true,(294457/1000000)⟩⟩,
   ⟨.support (.pentagon (3,6,5,1,4) false) [28,44],⟨136,true,(112863/1000000)⟩⟩,
   ⟨.support (.pentagon (3,6,1,9,4) false) [28,49],⟨369,true,(70539/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [36,11,4,3,39,42],⟨235,false,(674361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,3,8,true⟩) [40,26,9,5,7,24,32],⟨368,true,(100829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,3,4,true⟩) [42,22,56,12,44,45],⟨346,false,(269827/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,1,false⟩) [44,29,19,16,37,38],⟨17,false,(364629/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,false⟩) [44,29,19,16,1,54],⟨37,true,(64183/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,4,false⟩) [44,29,19,16,2,41],⟨47,false,(568139/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,1,2,true⟩) [44,29,19,16,42,43],⟨127,false,(72099/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,9,false⟩) [44,29,19,16,13,46,47],⟨279,false,(349517/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,1,true⟩) [58,30,25,22,0,1,3],⟨16,true,(178669/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [58,30,25,22,55,16,20],⟨167,true,(60391/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [46,57,27,22,11,15,21],⟨156,true,(98991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,3,false⟩) [65,35,27,26,42,16,17],⟨136,false,(500791/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,6),7,0,1,true⟩) [60,34,31,29,1,2,66],⟨17,true,(242083/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,6),7,1,5,false⟩) [60,34,31,29,15,18,68],⟨157,true,(55689/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [29,62,8],⟨34,true,(157183/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,12,67],⟨127,true,(153391/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [29,1,16,72,44],⟨37,true,(16079/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [29,74,8],⟨34,true,(39329/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [64,26,67,12,36,61],⟨16,false,(133633/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,false⟩) [44,29,19,16,1,75],⟨37,true,(128673/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [58,30,25,22,73,16,71],⟨167,true,(15627/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [29,77,8],⟨34,true,(314673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,12,78],⟨127,true,(38877/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [29,1,16,79,44],⟨37,true,(128679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [29,81,8],⟨34,true,(314679/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [36,11,4,3,81,16,23],⟨357,true,(12161/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,false⟩) [44,29,19,16,1,82],⟨37,true,(3217/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [58,30,25,22,80,16,71],⟨167,true,(157/1250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [29,84,8],⟨34,true,(7867/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,12,85],⟨127,true,(779/2500)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [29,83,33],⟨345,true,(35411/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 6)) [88,12,30,10,28,11,42],⟨456,true,(24273/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [44,29,19,16,68,30,89],⟨567,true,(19649/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [58,30,25,22,87,16,71],⟨167,true,(125681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,12,91],⟨127,true,(311681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [25,26,90],⟨257,true,(56849/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [58,30,25,22,92,16,71],⟨167,true,(31423/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,12,94],⟨127,true,(77923/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [58,30,25,22,95,16,71],⟨167,true,(125693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,12,96],⟨127,true,(311693/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [58,30,25,22,97,16,71],⟨167,true,(62847/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,12,98],⟨127,true,(155847/500000)⟩⟩]

def recordsRootppppmpmp : Array Endpoint := recordsThrough seedsRootppppmpmp stepsRootppppmpmp 50

theorem recordsRootppppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmp) : RecordsHold A recordsRootppppmpmp := by
  have hsigns := signsRootppppmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmpmp_sound S hp) (ancestorsRootppppmpmp_sound S hp) seedsRootppppmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmpmp stepsRootppppmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmpmp stepsRootppppmpmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmpmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmpmp stepsRootppppmpmp 50) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmpmp.drop 48).take 2) (by decide +kernel)
  exact h2

def factorsRootppppmpmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(2,3,5),6,0,1,true⟩,58,30,25,22,0,1,3⟩,[((-36768573/1000000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((-93/1000),[0,4]),((674361/1000000),[0,6])]⟩,
   ⟨.endpoint (2,5,7) false 93,[((-56849/200000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,5,6) [7] true (.standard 0),(3,4,6),(3,4,5),(3,5,6),true,true,true,(2697/5000),28,48⟩,[((33106660643763/125000000000000),[]),((-58513329603/125000000000),[2,3]),((-651/2500),[2,4]),((91063329603/125000000000),[2,6]),((279/1000),[3,5]),((23638329603/125000000000),[3,7]),((-279/1000),[4]),((2697/5000),[4,7]),((651/2500),[5]),((-2697/5000),[5,6]),((-23638329603/125000000000),[6]),((-91063329603/125000000000),[7])]⟩]

def polynomialsRootppppmpmp : List Polynomial := factorsRootppppmpmp.map PhysicalFactor.polynomial

theorem factorsRootppppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmp) : ∀ p ∈ polynomialsRootppppmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmpmp_sound S hp) (signsRootppppmpmp_sound S hp) (recordsRootppppmpmp_sound S hp)
  decide +kernel

def midRootppppmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(276637/500000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(547193/1000000)),((105749/1000000),(599997/1000000)),((68043/250000),(171459/200000)),((37733/200000),(722957/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmpmp : List Cut := [
   ⟨1,4,false,(547193/1000000)⟩,
   ⟨2,7,false,(722957/1000000)⟩,
   ⟨0,6,true,(68043/250000)⟩]

theorem midRootppppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmp) : midRootppppmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmp) : boxRootppppmpmp.Holds x := by
  have hb := midRootppppmpmp_sound S hp
  have hf := factorsRootppppmpmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(547193/1000000)),((105749/1000000),(599997/1000000)),((68043/250000),(171459/200000)),((37733/200000),(722957/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmpmp.drop 0).take 3) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
