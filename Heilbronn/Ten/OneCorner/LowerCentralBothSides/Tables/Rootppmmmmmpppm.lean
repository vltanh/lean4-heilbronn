module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmmppp

/-! Exact signed and affine deductions for rootppmmmmmpppm. -/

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

def pathRootppmmmmmpppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true,Bracket.fact (4,6,8) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,7) false]

def inputRootppmmmmmpppm : Box := [((347/500),(219801/250000)),((104617/250000),(875661/1000000)),((93/250),(427053/500000)),((204847/500000),(875661/1000000)),((105773/1000000),(617011/1000000)),((132347/1000000),(599997/1000000)),((42637/100000),(171459/200000)),((349071/1000000),(430813/500000)),((31793/125000),(95161/125000)),((271159/1000000),(38759/50000)),((356243/500000),1),((21241/200000),(9588/15625)),((105773/1000000),(227731/500000)),((837167/1000000),1)]

theorem inputRootppmmmmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppm) : inputRootppmmmmmpppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))) (boxRootppmmmmmppp_sound S (scope_sound (earlier := pathRootppmmmmmppp) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmmpppm : List SignStep := [
   .box (0,6,9) true (17747503711/500000000000),
   .box (1,4,5) false (-35439501541/500000000000),
   .box (2,3,5) true (46306375977/500000000000),
   .box (3,5,9) false (6431807289/250000000000),
   .box (4,5,8) true (64181189639/1000000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,0,6) false),
   .plucker ⟨4,1,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) true)]

def tableRootppmmmmmpppm : List SFact := conclusions (initial ++ pathRootppmmmmmpppm) traceRootppmmmmmpppm

theorem signsRootppmmmmmpppm_checked :
    replaySigns inputRootppmmmmmpppm (initial ++ pathRootppmmmmmpppm) traceRootppmmmmmpppm = some tableRootppmmmmmpppm := by decide +kernel

theorem signsRootppmmmmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppm) : AllHold (SFact.Holds V) tableRootppmmmmmpppm :=
  S.stage_signs hp (inputRootppmmmmmpppm_sound S hp) signsRootppmmmmmpppm_checked

def seedsRootppmmmmmpppm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(36302099/125000000)),
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.floor (0,2,7) true,(28367841103/250000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(206018579/500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 2,(148193/1000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 3,(37697/250000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,8) false [6],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(98991/1000000)⟩ 4,(98991/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [6],(279/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,8) true [6],(279/1000)),
   (.cap (0,1,6) false .box,(37686859659/50000000000)),
   (.cap (0,6,9) true .box,(820372713117/1000000000000)),
   (.cap (1,3,4) true .box,(293981421/500000000)),
   (.cap (1,4,8) false .box,(164141831499/200000000000)),
   (.cap (2,3,4) true .box,(147256481511/250000000000)),
   (.cap (2,3,9) true .box,(84860667567/100000000000)),
   (.cap (3,4,9) true .box,(503736156387/1000000000000))]

def ancestorsRootppmmmmmpppm : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 124,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 126,
   recordAt recordsRootppmmmmmppp 14]

theorem seedsRootppmmmmmpppm_checked :
    (seedsRootppmmmmmpppm.all (fun (b,v) => b.check inputRootppmmmmmpppm tableRootppmmmmmpppm ancestorsRootppmmmmmpppm v)) = true := by decide +kernel

theorem ancestorsRootppmmmmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppm) : RecordsHold A ancestorsRootppmmmmmpppm := by
  intro i hi
  have h : i < 5 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppm) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppm) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppm) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsRootppmmmmmppp_sound S (scope_sound (earlier := pathRootppmmmmmppp) (later := pathRootppmmmmmpppm) (by decide +kernel) hp)) 14

def stepsRootppmmmmmpppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [37,23,11],⟨17,false,(283869/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [21,2,10],⟨17,true,(284991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [2,11,3,10,44],⟨56,true,(32229/250000)⟩⟩,
   ⟨.support (.pentagon (3,7,1,9,4) false) [30,43],⟨379,true,(141617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [37,23,11,45,4,12,26],⟨237,true,(140357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [42,47,28,48,13,15,22],⟨157,true,(12381/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,4,true⟩) [42,47,28,48,41,43],⟨347,false,(15949/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,0,2,false⟩) [50,34,32,29,4,5,6],⟨26,true,(177121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [49,2,10],⟨17,true,(35631/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [44,49,10],⟨15,false,(37569/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [48,28,47],⟨239,true,(187487/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [8,52,1,11,37],⟨37,true,(151/1250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 9)) [28,3,25,51,14,11,38],⟨127,true,(21859/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,3,false⟩) [44,49,10,2,1,55],⟨35,true,(13347/100000)⟩⟩]

def recordsRootppmmmmmpppm : Array Endpoint := recordsThrough seedsRootppmmmmmpppm stepsRootppmmmmmpppm 14

theorem recordsRootppmmmmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppm) : RecordsHold A recordsRootppmmmmmpppm := by
  have hsigns := signsRootppmmmmmpppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmmpppm_sound S hp) (ancestorsRootppmmmmmpppm_sound S hp) seedsRootppmmmmmpppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmmpppm stepsRootppmmmmmpppm 14) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmmmpppm.drop 0).take 14) (by decide +kernel)
  exact h0

def factorsRootppmmmmmpppm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,6,1),7,0,1,false⟩,37,23,52,11,0,37,0⟩,[((532683397524529996281/2500000000000000000000),[]),((35631/125000),[0,6]),((-37686859659/50000000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,0,2,false⟩,37,23,52,11,0,51,0⟩,[((-93/1000),[0,1]),((-35631/125000),[1,7]),((37686859659/50000000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,0,3,false⟩,37,23,52,11,0,8,1⟩,[((-93/1000),[0]),((35631/125000),[2,6]),((-37686859659/50000000000),[2,8]),((-35631/125000),[7]),((37686859659/50000000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,0,6,false⟩,37,23,52,11,0,0,3⟩,[((-93/1000),[0,6]),((37686859659/50000000000),[6,9]),((-37686859659/50000000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,37,23,52,11,3,0,0⟩,[((33036859659/50000000000),[0,6]),((-37686859659/50000000000),[0,8]),((-37686859659/50000000000),[6,9]),((37686859659/50000000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,3,8,true⟩,37,23,52,11,9,33,17⟩,[((-1314504748287/50000000000000),[]),((-93/1000),[0]),((93/1000),[0,10]),((35631/125000),[2,6]),((-37686859659/50000000000),[2,8]),((14134459659/50000000000),[2,10]),((-35631/125000),[6,11]),((-35631/125000),[7]),((35631/125000),[7,10]),((37686859659/50000000000),[8,11]),((37686859659/50000000000),[9]),((-37686859659/50000000000),[9,10]),((-14134459659/50000000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,7,1),5,0,1,false⟩,44,49,2,10,0,44,0⟩,[((8024692761/50000000000),[]),((-283869/500000),[0,4]),((93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,8,4),6,4,8,true⟩,40,35,18,24,19,0,0⟩,[((-93/1000),[0,3]),((93/1000),[0,10]),((164141831499/200000000000),[3,7]),((-145541831499/200000000000),[3,11]),((-164141831499/200000000000),[6]),((164141831499/200000000000),[6,11]),((-164141831499/200000000000),[7,10]),((145541831499/200000000000),[10])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,1,2,false⟩,42,47,28,48,0,12,14⟩,[((-93/1000),[0]),((-61524967567/100000000000),[0,1]),((84860667567/100000000000),[0,8]),((-140357/1000000),[0,12]),((-93/1000),[1,2]),((84860667567/100000000000),[1,9]),((-140357/1000000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,2,9,true⟩,42,47,28,48,0,54,0⟩,[((-93/1000),[1,2]),((84860667567/100000000000),[1,9]),((-75560667567/100000000000),[1,13]),((93/1000),[2,12]),((84860667567/100000000000),[8,13]),((-84860667567/100000000000),[9,12]),((-93/1000),[13])]⟩,
   ⟨.endpoint (0,1,7) false 44,[((283869/500000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 53,[((37569/100000),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (2,3,8) false 27,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) true 28,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (3,4,7) true 30,[((721/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,6) true 29,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,6) false 31,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,7) true 32,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (3,6,8) true 33,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 36,[((-279/1000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (4,6,8) true 35,[((-93/1000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (1,2,7) true 56,[((-21859/200000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,3,7) false 16,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,4,9) true 20,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) false 23,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,5) true 57,[((-13347/100000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,7) false 52,[((-35631/125000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 3,[((-347/500),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 10,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,6) false 46,[((-32229/250000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 11,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,3,4,9) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,7,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,9]),((-1),[8]),(1,[8,11]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,1,7) [6] true (.standard 0),(3,4,7),(1,3,4),(1,3,7),true,true,false,(2697/5000),30,39⟩,[((81760604541/500000000000),[]),((651/2500),[0]),((279/1000),[0,3]),((-2697/5000),[0,8]),((-163781421/500000000),[2,3]),((293981421/500000000),[2,8]),((24281421/500000000),[3,9]),((-24281421/500000000),[8]),((-293981421/500000000),[9])]⟩]

def polynomialsRootppmmmmmpppm : List Polynomial := factorsRootppmmmmmpppm.map PhysicalFactor.polynomial

theorem factorsRootppmmmmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppm) : ∀ p ∈ polynomialsRootppmmmmmpppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmmpppm_sound S hp) (signsRootppmmmmmpppm_sound S hp) (recordsRootppmmmmmpppm_sound S hp)
  decide +kernel

def midRootppmmmmmpppm : Box := [((347/500),(219801/250000)),((104617/250000),(875661/1000000)),((93/250),(427053/500000)),((204847/500000),(875661/1000000)),((105773/1000000),(617011/1000000)),((132347/1000000),(599997/1000000)),((42637/100000),(171459/200000)),((349071/1000000),(430813/500000)),((31793/125000),(95161/125000)),((271159/1000000),(38759/50000)),((356243/500000),1),((21241/200000),(9588/15625)),((105773/1000000),(227731/500000)),((837167/1000000),1)]

def boxRootppmmmmmpppm : Box := [((851997/1000000),(21833/25000)),((76209/100000),(814173/1000000)),((26357/50000),(537259/1000000)),((76209/100000),(419953/500000)),((10649/100000),(55039/200000)),((54979/250000),(25383/100000)),((198667/250000),(203639/250000)),((280311/500000),(17763/31250)),((196493/500000),(502919/1000000)),((519607/1000000),(306023/500000)),((957353/1000000),1),((55363/500000),(177759/1000000)),((105773/1000000),(26051/100000)),((957003/1000000),1)]

def cutsRootppmmmmmpppm : List Cut := [
   ⟨11,4,false,(541341/1000000)⟩,
   ⟨29,0,true,(404761/500000)⟩,
   ⟨29,6,true,(15787/20000)⟩,
   ⟨27,8,true,(324211/1000000)⟩,
   ⟨10,8,false,(28053/40000)⟩,
   ⟨16,7,true,(209773/500000)⟩,
   ⟨24,9,false,(191019/250000)⟩,
   ⟨17,7,true,(478183/1000000)⟩,
   ⟨20,10,true,(34761/40000)⟩,
   ⟨26,5,true,(172817/1000000)⟩,
   ⟨30,5,true,(86751/500000)⟩,
   ⟨31,5,true,(209373/1000000)⟩,
   ⟨37,9,false,(29479/40000)⟩,
   ⟨34,11,false,(577319/1000000)⟩,
   ⟨0,8,false,(673417/1000000)⟩,
   ⟨1,9,true,(140361/500000)⟩,
   ⟨6,4,false,(229759/500000)⟩,
   ⟨23,3,true,(297009/500000)⟩,
   ⟨23,12,false,(48427/125000)⟩,
   ⟨23,13,true,(187747/200000)⟩,
   ⟨18,11,false,(104323/250000)⟩,
   ⟨15,7,false,(175183/250000)⟩,
   ⟨32,9,true,(289319/1000000)⟩,
   ⟨16,2,false,(732581/1000000)⟩,
   ⟨24,9,false,(703229/1000000)⟩,
   ⟨17,2,false,(687111/1000000)⟩,
   ⟨17,7,true,(120961/250000)⟩,
   ⟨20,6,false,(168683/200000)⟩,
   ⟨20,10,true,(906379/1000000)⟩,
   ⟨31,5,true,(213529/1000000)⟩,
   ⟨19,8,false,(5299/8000)⟩,
   ⟨33,1,true,(297009/500000)⟩,
   ⟨4,9,false,(702119/1000000)⟩,
   ⟨5,8,false,(661317/1000000)⟩,
   ⟨6,4,false,(7149/15625)⟩,
   ⟨12,1,false,(419953/500000)⟩,
   ⟨18,2,true,(425269/1000000)⟩,
   ⟨18,6,false,(842101/1000000)⟩,
   ⟨18,11,false,(10067/40000)⟩,
   ⟨15,7,false,(651/1000)⟩,
   ⟨29,0,true,(824129/1000000)⟩,
   ⟨14,8,false,(78057/125000)⟩,
   ⟨32,9,true,(296719/1000000)⟩,
   ⟨13,8,true,(81977/250000)⟩,
   ⟨16,2,false,(324881/500000)⟩,
   ⟨24,9,false,(135981/200000)⟩,
   ⟨17,2,false,(611189/1000000)⟩,
   ⟨17,7,true,(65419/125000)⟩,
   ⟨20,3,true,(76209/100000)⟩,
   ⟨20,6,false,(837919/1000000)⟩,
   ⟨20,10,true,(36357/40000)⟩,
   ⟨31,5,true,(54979/250000)⟩,
   ⟨33,1,true,(76209/100000)⟩,
   ⟨33,3,false,(419953/500000)⟩,
   ⟨35,12,false,(75181/250000)⟩,
   ⟨36,8,false,(290677/500000)⟩,
   ⟨1,9,true,(149803/500000)⟩,
   ⟨2,9,true,(152147/500000)⟩,
   ⟨3,9,true,(306491/1000000)⟩,
   ⟨6,4,false,(54781/125000)⟩,
   ⟨7,10,true,(228007/250000)⟩,
   ⟨8,9,true,(77031/250000)⟩,
   ⟨9,8,true,(345391/1000000)⟩,
   ⟨9,9,true,(171203/500000)⟩,
   ⟨25,11,true,(55363/500000)⟩,
   ⟨12,1,false,(814173/1000000)⟩,
   ⟨12,2,true,(50163/100000)⟩,
   ⟨12,10,true,(957353/1000000)⟩,
   ⟨12,11,false,(44057/200000)⟩,
   ⟨23,0,false,(21833/25000)⟩,
   ⟨23,13,true,(957003/1000000)⟩,
   ⟨28,4,true,(10649/100000)⟩,
   ⟨18,2,true,(26357/50000)⟩,
   ⟨18,6,false,(163513/200000)⟩,
   ⟨18,11,false,(177759/1000000)⟩,
   ⟨15,6,false,(203639/250000)⟩,
   ⟨15,7,false,(17763/31250)⟩,
   ⟨29,0,true,(851997/1000000)⟩,
   ⟨29,6,true,(198667/250000)⟩,
   ⟨14,8,false,(502919/1000000)⟩,
   ⟨21,9,true,(433161/1000000)⟩,
   ⟨13,8,true,(196493/500000)⟩,
   ⟨13,9,true,(519607/1000000)⟩,
   ⟨13,12,false,(26051/100000)⟩,
   ⟨16,2,false,(537259/1000000)⟩,
   ⟨16,4,false,(55039/200000)⟩,
   ⟨16,5,false,(25383/100000)⟩,
   ⟨16,7,true,(280311/500000)⟩,
   ⟨22,9,false,(648253/1000000)⟩,
   ⟨24,9,false,(306023/500000)⟩]

theorem midRootppmmmmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppm) : midRootppmmmmmpppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmmpppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmmpppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppm) : boxRootppmmmmmpppm.Holds x := by
  have hb := midRootppmmmmmpppm_sound S hp
  have hf := factorsRootppmmmmmpppm_sound S hp
  have b0 : Box.Holds [((404761/500000),(219801/250000)),((297009/500000),(875661/1000000)),((93/250),(687111/1000000)),((297009/500000),(875661/1000000)),((105773/1000000),(229759/500000)),((213529/1000000),(599997/1000000)),((15787/20000),(168683/200000)),((120961/250000),(175183/250000)),((324211/1000000),(5299/8000)),((289319/1000000),(703229/1000000)),((906379/1000000),1),((21241/200000),(104323/250000)),((105773/1000000),(48427/125000)),((187747/200000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmmpppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((824129/1000000),(219801/250000)),((76209/100000),(419953/500000)),((425269/1000000),(611189/1000000)),((76209/100000),(419953/500000)),((105773/1000000),(54781/125000)),((54979/250000),(599997/1000000)),((15787/20000),(837919/1000000)),((65419/125000),(651/1000)),((345391/1000000),(290677/500000)),((171203/500000),(135981/200000)),((228007/250000),1),((21241/200000),(10067/40000)),((105773/1000000),(75181/250000)),((187747/200000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmmmmmpppm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((851997/1000000),(21833/25000)),((76209/100000),(814173/1000000)),((26357/50000),(537259/1000000)),((76209/100000),(419953/500000)),((10649/100000),(55039/200000)),((54979/250000),(25383/100000)),((198667/250000),(203639/250000)),((280311/500000),(17763/31250)),((196493/500000),(502919/1000000)),((519607/1000000),(306023/500000)),((957353/1000000),1),((55363/500000),(177759/1000000)),((105773/1000000),(26051/100000)),((957003/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppmmmmmpppm.drop 64).take 26) (by decide +kernel)
  exact b2

theorem terminalRootppmmmmmpppm_checked : emptyBox polynomialsRootppmmmmmpppm[17]! boxRootppmmmmmpppm = true := by decide +kernel

theorem caseRootppmmmmmpppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppm) : False :=
  by
  apply emptyBox_sound terminalRootppmmmmmpppm_checked (boxRootppmmmmmpppm_sound S hp)
  apply factorsRootppmmmmmpppm_sound S hp
  exact List.getElem_mem (l := polynomialsRootppmmmmmpppm) (n := 17) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
