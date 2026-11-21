module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppm

/-! Exact signed and affine deductions for rootppppmppmm. -/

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

def pathRootppppmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false]

def inputRootppppmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((361027/1000000),(171459/200000)),((37733/200000),(63941/100000)),((56821/250000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmm) : inputRootppppmppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmm) (by decide +kernel) hp))) (boxRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmm : List SignStep := [
   .box (0,6,9) true (-5236959889/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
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
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmm : List SFact := conclusions (initial ++ pathRootppppmppmm) traceRootppppmppmm

theorem signsRootppppmppmm_checked :
    replaySigns inputRootppppmppmm (initial ++ pathRootppppmppmm) traceRootppppmppmm = some tableRootppppmppmm := by decide +kernel

theorem signsRootppppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmm) : AllHold (SFact.Holds V) tableRootppppmppmm :=
  S.stage_signs hp (inputRootppppmppmm_sound S hp) signsRootppppmppmm_checked

def seedsRootppppmppmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.ancestor ⟨79,true,(94601/1000000)⟩ 2,(94601/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨157,true,(19731/200000)⟩ 3,(19731/200000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨245,true,(162063/1000000)⟩ 4,(162063/1000000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 5,(60101/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(131939/1000000)⟩ 6,(131939/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,6) true .box,(56232209099/100000000000)),
   (.ancestor ⟨37,false,(742613/1000000)⟩ 7,(742613/1000000)),
   (.ancestor ⟨67,false,(127537/200000)⟩ 8,(127537/200000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 9,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.ancestor ⟨126,false,(509311/1000000)⟩ 10,(509311/1000000)),
   (.ancestor ⟨135,false,(47183/62500)⟩ 11,(47183/62500)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 12,(674361/1000000)),
   (.ancestor ⟨237,false,(297859/500000)⟩ 13,(297859/500000)),
   (.cap (2,4,5) true .box,(773729599997/1000000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨347,false,(423169/1000000)⟩ 14,(423169/1000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmppmm : Array Endpoint := #[
   recordAt recordsGlobalFinal 135,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppppmppm 10,
   recordAt recordsRootppppmppm 78,
   recordAt recordsRootppppmppm 27,
   recordAt recordsGlobalFinal 136,
   recordAt recordsRootppppmppm 59,
   recordAt recordsRootppppmppm 57,
   recordAt recordsRootppppmppm 64,
   recordAt recordsRootppppmppm 46,
   recordAt recordsRootppppmppm 62,
   recordAt recordsRootppppmppm 53,
   recordAt recordsRootppppmppm 54,
   recordAt recordsRootppppmppm 58,
   recordAt recordsRootppppmppm 50]

theorem seedsRootppppmppmm_checked :
    (seedsRootppppmppmm.all (fun (b,v) => b.check inputRootppppmppmm tableRootppppmppmm ancestorsRootppppmppmm v)) = true := by decide +kernel

theorem ancestorsRootppppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmm) : RecordsHold A ancestorsRootppppmppmm := by
  intro i hi
  have h : i < 15 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmm) (by decide +kernel) hp)) 135
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 10
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 78
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 27
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 59
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 57
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 64
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 46
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 62
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 53
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 54
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 58
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmm) (by decide +kernel) hp)) 50

def stepsRootppppmppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [27,13,14],⟨145,true,(56931/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [8,49,10,11,38],⟨135,true,(156007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [8,27,16,13,10,24,40],⟨247,true,(93973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [42,25,20,17,51,24,27],⟨467,true,(46567/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [43,26,22,17,10,50,14],⟨156,true,(103719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [47,30,29,52,49,53,15],⟨157,true,(122981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [48,31,29,28,2,3,4],⟨17,true,(73623/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [48,31,29,28,19,45],⟨247,false,(277909/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [27,13,54],⟨145,true,(308981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [29,52,30],⟨469,true,(139567/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [8,57,10,11,38],⟨135,true,(83409/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,22,12,5,55,17,35],⟨126,true,(19247/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [9,25,57,17,10,23,44],⟨136,true,(46913/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [41,27,54,13,61,23,25],⟨367,true,(93101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [43,62,22,17,10,59,54],⟨156,true,(27301/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [47,30,29,52,57,63,15],⟨157,true,(127397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [27,13,64],⟨145,true,(313397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [8,65,10,11,38],⟨135,true,(8439/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [9,25,65,17,10,23,44],⟨136,true,(23589/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [41,27,64,13,67,23,25],⟨367,true,(93167/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [43,68,22,17,10,66,64],⟨156,true,(551/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [47,30,29,52,65,69,15],⟨157,true,(128199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [27,13,70],⟨145,true,(314199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [8,71,10,11,38],⟨135,true,(169137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [9,25,71,17,10,23,44],⟨136,true,(94453/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [41,27,70,13,73,23,25],⟨367,true,(93179/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [43,74,22,17,0,1,55],⟨16,true,(227327/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [43,74,22,17,10,72,70],⟨156,true,(110381/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [47,30,29,52,71,76,15],⟨157,true,(16043/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [27,13,77],⟨145,true,(39293/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [8,78,10,11,38],⟨135,true,(169201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [9,25,78,17,10,23,44],⟨136,true,(9447/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [37,17,80,60,32,33],⟨16,false,(150477/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [41,27,77,13,80,23,25],⟨367,true,(93181/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [43,82,22,17,10,79,77],⟨156,true,(110413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [47,30,29,52,78,83,15],⟨157,true,(128371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [27,13,84],⟨145,true,(314371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [17,22,82],⟨237,true,(279181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [8,85,10,11,38],⟨135,true,(169213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [9,25,85,17,10,23,44],⟨136,true,(47237/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [43,82,22,17,10,87,84],⟨156,true,(110419/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [47,30,29,52,85,89,15],⟨157,true,(16047/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [27,13,90],⟨145,true,(39297/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [8,91,10,11,38],⟨135,true,(33843/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [42,25,20,17,9,11,91],⟨146,true,(297617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [43,82,22,17,10,92,90],⟨156,true,(5521/50000)⟩⟩]

def recordsRootppppmppmm : Array Endpoint := recordsThrough seedsRootppppmppmm stepsRootppppmppmm 46

theorem recordsRootppppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmm) : RecordsHold A recordsRootppppmppmm := by
  have hsigns := signsRootppppmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmm_sound S hp) (ancestorsRootppppmppmm_sound S hp) seedsRootppppmppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmm stepsRootppppmppmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmm stepsRootppppmppmm 46) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmm.drop 24).take 22) (by decide +kernel)
  exact h1

def factorsRootppppmppmm : List PhysicalFactor := [
   ⟨.endpoint (4,5,7) false 27,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,7) false 52,[((-46567/500000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 58,[((-139567/500000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,7) true 12,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),36,75⟩,[((-28992603599/200000000000),[]),((-77063/200000),[0,6]),((1023/1000),[0,8]),((227327/1000000),[6,9]),((-227327/1000000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),34,6⟩,[((-21079374599478437/100000000000000000),[]),((374863/1000000),[1,7]),((-46067790901/100000000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppmm : List Polynomial := factorsRootppppmppmm.map PhysicalFactor.polynomial

theorem factorsRootppppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmm) : ∀ p ∈ polynomialsRootppppmppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmm_sound S hp) (signsRootppppmppmm_sound S hp) (recordsRootppppmppmm_sound S hp)
  decide +kernel

def midRootppppmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((361027/1000000),(171459/200000)),((37733/200000),(63941/100000)),((56821/250000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((364051/1000000),(171459/200000)),((37733/200000),(159809/250000)),((114911/500000),(183781/250000)),((253187/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppmm : List Cut := [
   ⟨2,7,false,(159809/250000)⟩,
   ⟨1,8,false,(394403/500000)⟩,
   ⟨0,8,false,(183781/250000)⟩,
   ⟨4,8,true,(114659/500000)⟩,
   ⟨5,6,true,(364051/1000000)⟩,
   ⟨3,9,true,(253187/500000)⟩,
   ⟨4,8,true,(114911/500000)⟩]

theorem midRootppppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmm) : midRootppppmppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmm) : boxRootppppmppmm.Holds x := by
  have hb := midRootppppmppmm_sound S hp
  have hf := factorsRootppppmppmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((364051/1000000),(171459/200000)),((37733/200000),(159809/250000)),((114911/500000),(183781/250000)),((253187/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmm.drop 0).take 7) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
