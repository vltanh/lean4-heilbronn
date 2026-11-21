module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmmp

/-! Exact signed and affine deductions for rootppmmmmmpp. -/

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

def pathRootppmmmmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true,Bracket.fact (4,6,8) true]

def inputRootppmmmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((247581/1000000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpp) : inputRootppmmmmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpp) (by decide +kernel) hp))) (boxRootppmmmmmp_sound S (scope_sound (earlier := pathRootppmmmmmp) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmmpp : List SignStep := [
   .box (0,6,9) true (4517942023/100000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨4,1,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,2,3,7⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) true)]

def tableRootppmmmmmpp : List SFact := conclusions (initial ++ pathRootppmmmmmpp) traceRootppmmmmmpp

theorem signsRootppmmmmmpp_checked :
    replaySigns inputRootppmmmmmpp (initial ++ pathRootppmmmmmpp) traceRootppmmmmmpp = some tableRootppmmmmmpp := by decide +kernel

theorem signsRootppmmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpp) : AllHold (SFact.Holds V) tableRootppmmmmmpp :=
  S.stage_signs hp (inputRootppmmmmmpp_sound S hp) signsRootppmmmmmpp_checked

def seedsRootppmmmmmpp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(124287750509/1000000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.floor (0,2,7) true,(28367841103/250000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.ancestor ⟨79,true,(110967/1000000)⟩ 2,(110967/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 3,(148193/1000000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 5,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [6],(279/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,8) true [6],(279/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.ancestor ⟨17,false,(284107/500000)⟩ 6,(284107/500000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,6) true .box,(378873753907/500000000000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.cap (0,6,8) false .box,(817682743293/1000000000000)),
   (.cap (0,6,9) true .box,(83112321249/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,6) true .box,(93328168811/125000000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,8,9) true .box,(3021290301/3906250000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppmmmmmpp : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppmmmmmp 13,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 136,
   recordAt recordsGlobalFinal 127,
   recordAt recordsRootppmmmmmp 12]

theorem seedsRootppmmmmmpp_checked :
    (seedsRootppmmmmmpp.all (fun (b,v) => b.check inputRootppmmmmmpp tableRootppmmmmmpp ancestorsRootppmmmmmpp v)) = true := by decide +kernel

theorem ancestorsRootppmmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpp) : RecordsHold A ancestorsRootppmmmmmpp := by
  intro i hi
  have h : i < 7 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppmmmmmp_sound S (scope_sound (earlier := pathRootppmmmmmp) (later := pathRootppmmmmmpp) (by decide +kernel) hp)) 13
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpp) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpp) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpp) (by decide +kernel) hp)) 127
  · exact S.area_record (recordsRootppmmmmmp_sound S (scope_sound (earlier := pathRootppmmmmmp) (later := pathRootppmmmmmpp) (by decide +kernel) hp)) 12

def stepsRootppmmmmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,4,8) 6)) [51,36,19],⟨168,false,(16433/25000)⟩⟩,
   ⟨.support (.pentagon (3,7,1,9,4) false) [32,57],⟨379,true,(70539/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [41,21,12,3,5,14,24],⟨237,true,(8607/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,2,8,false⟩) [47,39,13,12,9,28,30],⟨278,true,(99011/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [49,27,21,16,43,9,46],⟨78,false,(750861/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,2,9,false⟩) [51,36,22,19,17,55,56],⟨269,false,(339059/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [53,60,29,61,0,1,4],⟨17,true,(1367/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [53,60,29,61,15,18,20],⟨157,true,(98991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,4,true⟩) [53,60,29,61,52,57],⟨347,false,(53533/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,4,8,false⟩) [53,60,29,61,54,33,58],⟨478,false,(607499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [67,35,34,31,25,26,62],⟨268,true,(98769/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [68,38,36,35,45,63],⟨68,false,(781393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [61,29,60],⟨239,true,(37179/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 3 6 7)) [11,29,34,10,12,71,64],⟨37,true,(115153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,60,5,23,1,29,48],⟨79,true,(23451/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [40,15,7,2,73,23,29],⟨579,true,(19183/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,2,true⟩) [41,21,12,65,40,44],⟨27,false,(16867/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,2,8,false⟩) [47,39,73,12,9,69,30],⟨278,true,(3993/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [49,27,21,16,43,9,70],⟨78,false,(37317/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [67,35,34,31,25,26,76],⟨268,true,(98911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [68,38,36,35,45,77],⟨68,false,(780701/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,2,8,false⟩) [47,39,73,12,9,78,30],⟨278,true,(19969/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [49,27,21,16,43,9,79],⟨78,false,(373127/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [67,35,34,31,25,26,80],⟨268,true,(49457/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [68,38,36,35,45,81],⟨68,false,(48793/62500)⟩⟩]

def recordsRootppmmmmmpp : Array Endpoint := recordsThrough seedsRootppmmmmmpp stepsRootppmmmmmpp 25

theorem recordsRootppmmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpp) : RecordsHold A recordsRootppmmmmmpp := by
  have hsigns := signsRootppmmmmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmmpp_sound S hp) (ancestorsRootppmmmmmpp_sound S hp) seedsRootppmmmmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmmpp stepsRootppmmmmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmmmmmpp stepsRootppmmmmmpp 25) :=
    S.run_area hsigns h0 (ss := (stepsRootppmmmmmpp.drop 24).take 1) (by decide +kernel)
  exact h1

def factorsRootppmmmmmpp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(1,8,4),6,0,2,false⟩,51,36,19,22,0,9,6⟩,[((-328010968473/6250000000000),[]),((-93/1000),[0,1]),((-93/1000),[1]),((5270749661/6250000000),[1,7]),((-93/1000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,53,60,29,61,0,1,4⟩,[((-22547555437473/500000000000000),[]),((-93/1000),[0]),((-70539/500000),[0,1]),((428341832661/500000000000),[0,8]),((-8607/62500),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(3,4,7),6,0,2,false⟩,67,35,34,31,5,6,8⟩,[((-727152870993199/25000000000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((53533/100000),[1,7]),((-93/1000),[1,9])]⟩,
   ⟨.endpoint (4,7,8) true 37,[((-279/1000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,1,7) [6] true (.standard 0),(3,4,7),(1,3,4),(1,3,7),true,true,false,(2697/5000),32,50⟩,[((2235128098959/12500000000000),[]),((651/2500),[0]),((279/1000),[0,3]),((-2697/5000),[0,8]),((-4359602079/12500000000),[2,3]),((7614602079/12500000000),[2,8]),((872102079/12500000000),[3,9]),((-872102079/12500000000),[8]),((-7614602079/12500000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),75,0⟩,[((-4705893/25000000),[]),((-2177/6250),[0,1]),((1023/1000),[0,8]),((279/1000),[1,9])]⟩]

def polynomialsRootppmmmmmpp : List Polynomial := factorsRootppmmmmmpp.map PhysicalFactor.polynomial

theorem factorsRootppmmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpp) : ∀ p ∈ polynomialsRootppmmmmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmmpp_sound S hp) (signsRootppmmmmmpp_sound S hp) (recordsRootppmmmmmpp_sound S hp)
  decide +kernel

def midRootppmmmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((247581/1000000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmmmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((173619/500000),(430813/500000)),((254297/1000000),(416751/500000)),((271159/1000000),(782881/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppmmmmmpp : List Cut := [
   ⟨3,8,false,(416751/500000)⟩,
   ⟨5,8,true,(62393/250000)⟩,
   ⟨0,7,true,(250953/1000000)⟩,
   ⟨1,8,true,(254297/1000000)⟩,
   ⟨2,7,true,(173619/500000)⟩,
   ⟨4,9,false,(782881/1000000)⟩]

theorem midRootppmmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpp) : midRootppmmmmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpp) : boxRootppmmmmmpp.Holds x := by
  have hb := midRootppmmmmmpp_sound S hp
  have hf := factorsRootppmmmmmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((173619/500000),(430813/500000)),((254297/1000000),(416751/500000)),((271159/1000000),(782881/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmmpp.drop 0).take 6) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
