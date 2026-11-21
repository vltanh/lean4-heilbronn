module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmm

/-! Exact signed and affine deductions for rootppppmppmmp. -/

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

def pathRootppppmppmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) true]

def inputRootppppmppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((364051/1000000),(171459/200000)),((37733/200000),(159809/250000)),((114911/500000),(183781/250000)),((253187/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmp) : inputRootppppmppmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmp) (by decide +kernel) hp))) (boxRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmmp : List SignStep := [
   .box (0,6,9) true (-6540124171/500000000000),
   .box (0,7,8) false (22577806151/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmmp : List SFact := conclusions (initial ++ pathRootppppmppmmp) traceRootppppmppmmp

theorem signsRootppppmppmmp_checked :
    replaySigns inputRootppppmppmmp (initial ++ pathRootppppmppmmp) traceRootppppmppmmp = some tableRootppppmppmmp := by decide +kernel

theorem signsRootppppmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmp) : AllHold (SFact.Holds V) tableRootppppmppmmp :=
  S.stage_signs hp (inputRootppppmppmmp_sound S hp) signsRootppppmppmmp_checked

def seedsRootppppmppmmp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 2,(156869/1000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.ancestor ⟨79,true,(94601/1000000)⟩ 3,(94601/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(19247/200000)⟩ 4,(19247/200000)),
   (.ancestor ⟨135,true,(33843/200000)⟩ 5,(33843/200000)),
   (.ancestor ⟨136,true,(47237/500000)⟩ 6,(47237/500000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 7,(37697/250000)),
   (.ancestor ⟨145,true,(39297/125000)⟩ 8,(39297/125000)),
   (.ancestor ⟨146,true,(297617/1000000)⟩ 9,(297617/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨156,true,(5521/50000)⟩ 10,(5521/50000)),
   (.ancestor ⟨157,true,(16047/125000)⟩ 11,(16047/125000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 12,(121583/1000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 13,(113207/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 14,(12089/15625)),
   (.ancestor ⟨16,false,(150477/200000)⟩ 15,(150477/200000)),
   (.cap (0,2,6) true .box,(140542267151/250000000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.ancestor ⟨67,false,(127537/200000)⟩ 16,(127537/200000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 17,(721/1000)),
   (.ancestor ⟨126,false,(509311/1000000)⟩ 18,(509311/1000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 19,(674361/1000000)),
   (.ancestor ⟨247,false,(277909/500000)⟩ 20,(277909/500000)),
   (.ancestor ⟨347,false,(423169/1000000)⟩ 21,(423169/1000000))]

def ancestorsRootppppmppmmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 124,
   recordAt recordsRootppppmppmm 7,
   recordAt recordsRootppppmppmm 60,
   recordAt recordsRootppppmppmm 92,
   recordAt recordsRootppppmppmm 88,
   recordAt recordsGlobalFinal 126,
   recordAt recordsRootppppmppmm 91,
   recordAt recordsRootppppmppmm 93,
   recordAt recordsRootppppmppmm 94,
   recordAt recordsRootppppmppmm 90,
   recordAt recordsGlobalFinal 134,
   recordAt recordsGlobalFinal 142,
   recordAt recordsGlobalFinal 120,
   recordAt recordsRootppppmppmm 81,
   recordAt recordsRootppppmppmm 36,
   recordAt recordsRootppppmppmm 37,
   recordAt recordsRootppppmppmm 39,
   recordAt recordsRootppppmppmm 42,
   recordAt recordsRootppppmppmm 56,
   recordAt recordsRootppppmppmm 46]

theorem seedsRootppppmppmmp_checked :
    (seedsRootppppmppmmp.all (fun (b,v) => b.check inputRootppppmppmmp tableRootppppmppmmp ancestorsRootppppmppmmp v)) = true := by decide +kernel

theorem ancestorsRootppppmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmp) : RecordsHold A ancestorsRootppppmppmmp := by
  intro i hi
  have h : i < 22 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 7
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 60
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 92
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 88
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 91
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 93
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 94
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 90
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 134
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 142
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 120
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 81
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 36
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 37
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 39
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 42
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 56
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmp) (by decide +kernel) hp)) 46

def stepsRootppppmppmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [36,4,1],⟨135,false,(2168/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [18,1,6],⟨16,true,(14821/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [8,31,22,17,9,27,48],⟨247,true,(102259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [38,18,6,1,37,44],⟨145,false,(134059/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [38,18,6,1,7,20,34],⟨579,true,(46617/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [51,31,19,17,12,26,29],⟨367,true,(23301/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [51,31,19,17,14,28,30],⟨378,true,(103821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [45,29,24,23,50,27,31],⟨467,true,(23569/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [23,25,53],⟨237,true,(69801/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [33,31,52],⟨459,true,(139617/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [33,55,34],⟨469,true,(70069/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [56,0,13,2,42],⟨37,true,(44979/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [35,0,21,59,20,5,40],⟨178,true,(47391/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [32,17,60],⟨148,true,(140391/500000)⟩⟩]

def recordsRootppppmppmmp : Array Endpoint := recordsThrough seedsRootppppmppmmp stepsRootppppmppmmp 14

theorem recordsRootppppmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmp) : RecordsHold A recordsRootppppmppmmp := by
  have hsigns := signsRootppppmppmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmmp_sound S hp) (ancestorsRootppppmppmmp_sound S hp) seedsRootppppmppmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmmp stepsRootppppmppmmp 14) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmmp.drop 0).take 14) (by decide +kernel)
  exact h0

def factorsRootppppmppmmp : List PhysicalFactor := [
   ⟨.endpoint (4,5,7) false 31,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 57,[((-139617/500000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 58,[((-70069/250000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,7) true 13,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 4,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),41,49⟩,[((-1890225877/10000000000),[]),((-77063/200000),[0,6]),((1023/1000),[0,8]),((14821/50000),[6,9]),((-14821/50000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),39,3⟩,[((-52684095891025313/250000000000000000),[]),((374863/1000000),[1,7]),((-115207732849/250000000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppmmp : List Polynomial := factorsRootppppmppmmp.map PhysicalFactor.polynomial

theorem factorsRootppppmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmp) : ∀ p ∈ polynomialsRootppppmppmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmmp_sound S hp) (signsRootppppmppmmp_sound S hp) (recordsRootppppmppmmp_sound S hp)
  decide +kernel

def midRootppppmppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((364051/1000000),(171459/200000)),((37733/200000),(159809/250000)),((114911/500000),(183781/250000)),((253187/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((191629/500000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((11379/31250),(171459/200000)),((37733/200000),(1993/3125)),((32483/125000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppmmp : List Cut := [
   ⟨2,7,false,(1993/3125)⟩,
   ⟨4,5,true,(33081/250000)⟩,
   ⟨5,8,true,(32483/125000)⟩,
   ⟨6,6,true,(11379/31250)⟩,
   ⟨1,3,true,(191629/500000)⟩,
   ⟨0,8,false,(45669/62500)⟩,
   ⟨3,9,true,(63383/125000)⟩]

theorem midRootppppmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmp) : midRootppppmppmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmp) : boxRootppppmppmmp.Holds x := by
  have hb := midRootppppmppmmp_sound S hp
  have hf := factorsRootppppmppmmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((191629/500000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((11379/31250),(171459/200000)),((37733/200000),(1993/3125)),((32483/125000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmmp.drop 0).take 7) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
