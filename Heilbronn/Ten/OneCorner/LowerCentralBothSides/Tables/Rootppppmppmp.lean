module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppm

/-! Exact signed and affine deductions for rootppppmppmp. -/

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

def pathRootppppmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) true]

def inputRootppppmppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((361027/1000000),(171459/200000)),((37733/200000),(63941/100000)),((56821/250000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmp) : inputRootppppmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmp) (by decide +kernel) hp))) (boxRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmp : List SignStep := [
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
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmp : List SFact := conclusions (initial ++ pathRootppppmppmp) traceRootppppmppmp

theorem signsRootppppmppmp_checked :
    replaySigns inputRootppppmppmp (initial ++ pathRootppppmppmp) traceRootppppmppmp = some tableRootppppmppmp := by decide +kernel

theorem signsRootppppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmp) : AllHold (SFact.Holds V) tableRootppppmppmp :=
  S.stage_signs hp (inputRootppppmppmp_sound S hp) signsRootppppmppmp_checked

def seedsRootppppmppmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.ancestor ⟨37,true,(112373/500000)⟩ 1,(112373/500000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 2,(148193/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 4,(121673/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(102499/1000000)⟩ 5,(102499/1000000)),
   (.ancestor ⟨157,true,(19731/200000)⟩ 6,(19731/200000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 7,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨245,true,(162063/1000000)⟩ 8,(162063/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(131939/1000000)⟩ 9,(131939/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨357,true,(131193/1000000)⟩ 10,(131193/1000000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 11,(113207/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨378,true,(1257/12500)⟩ 12,(1257/12500)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨567,true,(97753/1000000)⟩ 13,(97753/1000000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.ancestor ⟨16,false,(752601/1000000)⟩ 14,(752601/1000000)),
   (.cap (0,2,6) true .box,(56232209099/100000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.ancestor ⟨37,false,(742613/1000000)⟩ 15,(742613/1000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 16,(721/1000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 17,(674361/1000000)),
   (.cap (3,4,5) true .box,(91063329603/125000000000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000))]

def ancestorsRootppppmppmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppppmppm 52,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 137,
   recordAt recordsGlobalFinal 133,
   recordAt recordsRootppppmppm 77,
   recordAt recordsRootppppmppm 78,
   recordAt recordsGlobalFinal 131,
   recordAt recordsRootppppmppm 27,
   recordAt recordsRootppppmppm 59,
   recordAt recordsRootppppmppm 55,
   recordAt recordsGlobalFinal 142,
   recordAt recordsRootppppmppm 60,
   recordAt recordsRootppppmppm 76,
   recordAt recordsRootppppmppm 56,
   recordAt recordsRootppppmppm 57,
   recordAt recordsRootppppmppm 46,
   recordAt recordsRootppppmppm 54]

theorem seedsRootppppmppmp_checked :
    (seedsRootppppmppmp.all (fun (b,v) => b.check inputRootppppmppmp tableRootppppmppmp ancestorsRootppppmppmp v)) = true := by decide +kernel

theorem ancestorsRootppppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmp) : RecordsHold A ancestorsRootppppmppmp := by
  intro i hi
  have h : i < 18 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 52
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmp) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmp) (by decide +kernel) hp)) 133
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 77
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 78
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmp) (by decide +kernel) hp)) 131
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 27
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 59
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 55
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmp) (by decide +kernel) hp)) 142
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 60
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 76
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 56
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 57
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 46
  · exact S.area_record (recordsRootppppmppm_sound S (scope_sound (earlier := pathRootppppmppm) (later := pathRootppppmppmp) (by decide +kernel) hp)) 54

def stepsRootppppmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [25,27,31],⟨345,true,(317193/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [31,32,34],⟨456,true,(283753/1000000)⟩⟩,
   ⟨.support (.pentagon (4,5,2,8,3) true) [47,45],⟨458,true,(156041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [41,25,14,11,16,26,48],⟨567,true,(123571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,8,false⟩) [41,25,14,11,18,28,49],⟨578,true,(24297/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,1,true⟩) [44,31,27,25,1,2,3],⟨17,true,(83653/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [44,31,27,25,12,15,19],⟨179,true,(12059/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [44,31,27,25,42,43],⟨237,false,(144683/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [31,32,50],⟨456,true,(309571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,24,11,4,52,20,39],⟨126,true,(98747/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [41,25,14,11,16,26,55],⟨567,true,(127513/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [54,29,24,20,0,1,52],⟨16,true,(243249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [54,29,24,20,38,39],⟨67,false,(79267/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [54,29,24,20,8,10,17],⟨156,true,(51389/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [46,35,33,32,7,56,9],⟨127,true,(27233/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [46,35,33,32,13,60,19],⟨157,true,(12337/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [31,32,57],⟨456,true,(313513/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [41,25,14,11,60,26,63],⟨567,true,(128157/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [43,26,22,20,61,11,62],⟨167,true,(49869/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [54,29,24,20,8,10,62],⟨156,true,(1606/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [46,35,33,32,13,66,19],⟨157,true,(98697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [31,32,64],⟨456,true,(314157/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [41,25,14,11,66,26,68],⟨567,true,(128257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [31,32,69],⟨456,true,(314257/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [41,25,14,11,66,26,70],⟨567,true,(8017/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [31,32,71],⟨456,true,(9821/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [41,25,14,11,66,26,72],⟨567,true,(64137/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [31,32,73],⟨456,true,(157137/500000)⟩⟩]

def recordsRootppppmppmp : Array Endpoint := recordsThrough seedsRootppppmppmp stepsRootppppmppmp 28

theorem recordsRootppppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmp) : RecordsHold A recordsRootppppmppmp := by
  have hsigns := signsRootppppmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmp_sound S hp) (ancestorsRootppppmppmp_sound S hp) seedsRootppppmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmp stepsRootppppmppmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmp stepsRootppppmppmp 28) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmp.drop 24).take 4) (by decide +kernel)
  exact h1

def factorsRootppppmppmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,54,29,24,20,0,1,52⟩,[((-6268370249/125000000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((144683/250000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,5),7,0,1,true⟩,44,31,27,25,1,2,3⟩,[((-4781521028079/125000000000000),[]),((-93/1000),[0]),((-131193/1000000),[0,3]),((-93/1000),[0,4]),((91063329603/125000000000),[0,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),59,58⟩,[((-19281618483/125000000000),[]),((-6076/15625),[0,6]),((1023/1000),[0,8]),((243249/1000000),[6,9]),((-243249/1000000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),37,5⟩,[((-21079374599478437/100000000000000000),[]),((374863/1000000),[1,7]),((-46067790901/100000000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppmp : List Polynomial := factorsRootppppmppmp.map PhysicalFactor.polynomial

theorem factorsRootppppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmp) : ∀ p ∈ polynomialsRootppppmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmp_sound S hp) (signsRootppppmppmp_sound S hp) (recordsRootppppmppmp_sound S hp)
  decide +kernel

def midRootppppmppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((361027/1000000),(171459/200000)),((37733/200000),(63941/100000)),((56821/250000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppmp : List Cut := [
   ⟨2,8,true,(59129/250000)⟩,
   ⟨3,6,true,(364043/1000000)⟩,
   ⟨0,6,true,(364441/1000000)⟩,
   ⟨1,8,true,(6701/25000)⟩,
   ⟨0,6,true,(369507/1000000)⟩]

theorem midRootppppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmp) : midRootppppmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmp) : boxRootppppmppmp.Holds x := by
  have hb := midRootppppmppmp_sound S hp
  have hf := factorsRootppppmppmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmp.drop 0).take 5) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
