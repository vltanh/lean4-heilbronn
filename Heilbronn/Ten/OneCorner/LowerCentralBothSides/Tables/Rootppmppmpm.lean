module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmppmp

/-! Exact signed and affine deductions for rootppmppmpm. -/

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

def pathRootppmppmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) false,Bracket.fact (4,5,7) true,Bracket.fact (2,6,7) false]

def inputRootppmppmpm : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((155543/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((68713/250000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpm) : inputRootppmppmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmpm) (by decide +kernel) hp))) (boxRootppmppmp_sound S (scope_sound (earlier := pathRootppmppmp) (later := pathRootppmppmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppmppmpm : List SignStep := [
   .box (1,4,5) false (-15835993891/1000000000000),
   .box (3,5,9) false (22539958821/1000000000000),
   .box (4,5,8) true (16162033429/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (151134733553/250000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,2,4,5,6⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false)]

def tableRootppmppmpm : List SFact := conclusions (initial ++ pathRootppmppmpm) traceRootppmppmpm

theorem signsRootppmppmpm_checked :
    replaySigns inputRootppmppmpm (initial ++ pathRootppmppmpm) traceRootppmppmpm = some tableRootppmppmpm := by decide +kernel

theorem signsRootppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpm) : AllHold (SFact.Holds V) tableRootppmppmpm :=
  S.stage_signs hp (inputRootppmppmpm_sound S hp) signsRootppmppmpm_checked

def seedsRootppmppmpm : List (Seed × ℚ) := [
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5,6],(347/500)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨37,true,(25969/200000)⟩ 0,(25969/200000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(391537402631/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 2,(37697/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,2,7) true .box,(75471732903/100000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.ancestor ⟨123,false,(721/1000)⟩ 4,(721/1000)),
   (.cap (2,3,9) true .box,(854662837371/1000000000000)),
   (.cap (3,4,5) true .box,(87108971777/125000000000))]

def ancestorsRootppmppmpm : Array Endpoint := #[
   recordAt recordsRootppmppmp 25,
   recordAt recordsGlobalFinal 124,
   recordAt recordsGlobalFinal 126,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppmppmp 14]

theorem seedsRootppmppmpm_checked :
    (seedsRootppmppmpm.all (fun (b,v) => b.check inputRootppmppmpm tableRootppmppmpm ancestorsRootppmppmpm v)) = true := by decide +kernel

theorem ancestorsRootppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpm) : RecordsHold A ancestorsRootppmppmpm := by
  intro i hi
  have h : i < 5 := hi
  interval_cases i
  · exact S.area_record (recordsRootppmppmp_sound S (scope_sound (earlier := pathRootppmppmp) (later := pathRootppmppmpm) (by decide +kernel) hp)) 25
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmpm) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmpm) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmpm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppmppmp_sound S (scope_sound (earlier := pathRootppmppmp) (later := pathRootppmppmpm) (by decide +kernel) hp)) 14

def stepsRootppmppmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [33,24,9],⟨26,false,(284359/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,6,7⟩)) [3,8,1,9,38],⟨57,true,(64347/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,7⟩)) [23,3,24,1,38],⟨257,true,(64347/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,6))) [23,38,8],⟨25,false,(191359/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [38,23,8,1,5,21,29],⟨357,true,(3961/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [36,30,25,20,11,14,19],⟨156,true,(113239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [37,31,42,27,17,18,19],⟨179,true,(9663/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [28,15,43],⟨135,true,(299239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [33,40,39,1,0,13,44],⟨159,true,(93447/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [36,30,25,20,11,45,46],⟨156,true,(11549/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [37,31,42,27,17,18,46],⟨179,true,(96689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [28,15,47],⟨135,true,(30149/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [33,40,39,1,0,13,48],⟨159,true,(46727/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [36,30,25,20,11,49,50],⟨156,true,(14467/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [37,31,42,27,17,18,50],⟨179,true,(9669/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [28,15,51],⟨135,true,(37717/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [36,30,25,20,11,53,50],⟨156,true,(57881/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [28,15,54],⟨135,true,(150881/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [36,30,25,20,11,55,50],⟨156,true,(23153/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [28,15,56],⟨135,true,(60353/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [36,30,25,20,11,57,50],⟨156,true,(57883/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [28,15,58],⟨135,true,(150883/500000)⟩⟩]

def recordsRootppmppmpm : Array Endpoint := recordsThrough seedsRootppmppmpm stepsRootppmppmpm 22

theorem recordsRootppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpm) : RecordsHold A recordsRootppmppmpm := by
  have hsigns := signsRootppmppmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmppmpm_sound S hp) (ancestorsRootppmppmpm_sound S hp) seedsRootppmppmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmppmpm stepsRootppmppmpm 22) :=
    S.run_area hsigns hbase (ss := (stepsRootppmppmpm.drop 0).take 22) (by decide +kernel)
  exact h0

def factorsRootppmppmpm : List PhysicalFactor := [
   ⟨.endpoint (0,2,8) true 34,[((21/50),[]),((-1),[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 41,[((191359/500000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 38,[((284359/500000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (2,3,8) false 22,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) true 26,[((-279/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) false 24,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 25,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 27,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (4,7,9) false 32,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) true 31,[((-93/1000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (1,3,9) true 17,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,5) false 59,[((-150883/500000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 15,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 18,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 52,[((-9669/100000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,2,7) true 3,[((-347/500),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 4,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 1,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 2,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 6,[((-156869/1000000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,4,7) false 7,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,1,9) false 0,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,5,7) true 39,[((-64347/500000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 9,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (1,5,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,4]),((-1),[2,3]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,8,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,3,4,9) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,9,6) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,13]),((-1),[6,13]),((-1),[7]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.quadSupport (1,2,8,3) true (.original (.scalar 35)) [6] (.standard 0),[((-227/1250),[0,1]),((227/1250),[0,10]),((-2697/5000),[1,2]),((721/1000),[1,11]),((2697/5000),[2,10]),((-2697/5000),[11])]⟩]

def polynomialsRootppmppmpm : List Polynomial := factorsRootppmppmpm.map PhysicalFactor.polynomial

theorem factorsRootppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpm) : ∀ p ∈ polynomialsRootppmppmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmppmpm_sound S hp) (signsRootppmppmpm_sound S hp) (recordsRootppmppmpm_sound S hp)
  decide +kernel

def midRootppmppmpm : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((155543/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((68713/250000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

def boxRootppmppmpm : Box := [((160907/200000),(161049/200000)),((160907/200000),(26089/31250)),((582079/1000000),(145761/250000)),((65637/100000),(657889/1000000)),((239599/1000000),(122441/500000)),((111397/1000000),(118103/1000000)),((383659/1000000),(26499/40000)),((20887/62500),(625837/1000000)),((66777/100000),(42247/62500)),((831289/1000000),(847589/1000000)),((1949/2000),1),((111397/1000000),(9681/50000)),((106291/1000000),(109537/1000000)),((199807/200000),1)]

def cutsRootppmppmpm : List Cut := [
   ⟨15,1,true,(160907/200000)⟩,
   ⟨15,9,true,(198303/250000)⟩,
   ⟨7,8,false,(187793/250000)⟩,
   ⟨8,12,false,(400069/1000000)⟩,
   ⟨4,8,true,(207689/500000)⟩,
   ⟨20,3,false,(207439/250000)⟩,
   ⟨9,8,true,(1334/3125)⟩,
   ⟨5,6,false,(180341/250000)⟩,
   ⟨11,5,false,(573157/1000000)⟩,
   ⟨22,4,true,(201791/1000000)⟩,
   ⟨24,0,true,(160907/200000)⟩,
   ⟨31,10,true,(142629/200000)⟩,
   ⟨25,5,false,(571819/1000000)⟩,
   ⟨27,11,false,(609647/1000000)⟩,
   ⟨28,2,false,(20919/31250)⟩,
   ⟨28,3,true,(436801/1000000)⟩,
   ⟨29,12,false,(271839/1000000)⟩,
   ⟨0,11,false,(522041/1000000)⟩,
   ⟨19,11,false,(512539/1000000)⟩,
   ⟨3,1,false,(26089/31250)⟩,
   ⟨3,2,true,(582079/1000000)⟩,
   ⟨3,10,true,(1949/2000)⟩,
   ⟨3,11,false,(9681/50000)⟩,
   ⟨10,13,true,(108033/125000)⟩,
   ⟨13,0,false,(217863/250000)⟩,
   ⟨13,3,true,(582079/1000000)⟩,
   ⟨13,13,true,(188331/200000)⟩,
   ⟨17,5,true,(111397/1000000)⟩,
   ⟨1,5,false,(475701/1000000)⟩,
   ⟨18,7,true,(20887/62500)⟩,
   ⟨2,7,false,(706891/1000000)⟩,
   ⟨15,9,true,(831289/1000000)⟩,
   ⟨7,8,false,(42247/62500)⟩,
   ⟨8,3,true,(64779/100000)⟩,
   ⟨14,8,true,(254607/500000)⟩,
   ⟨14,13,true,(118973/125000)⟩,
   ⟨23,6,true,(305091/1000000)⟩,
   ⟨6,6,true,(383659/1000000)⟩,
   ⟨20,3,false,(701263/1000000)⟩,
   ⟨20,8,true,(1263/2000)⟩,
   ⟨9,3,false,(657889/1000000)⟩,
   ⟨9,4,false,(122441/500000)⟩,
   ⟨9,5,false,(369539/1000000)⟩,
   ⟨9,8,true,(66777/100000)⟩,
   ⟨9,9,false,(847589/1000000)⟩,
   ⟨5,6,false,(26499/40000)⟩,
   ⟨12,7,false,(700937/1000000)⟩,
   ⟨22,4,true,(239599/1000000)⟩,
   ⟨22,5,false,(118103/1000000)⟩,
   ⟨26,7,false,(126071/200000)⟩,
   ⟨28,0,false,(161049/200000)⟩,
   ⟨28,2,false,(145761/250000)⟩,
   ⟨28,3,true,(65637/100000)⟩,
   ⟨28,12,false,(109537/1000000)⟩,
   ⟨28,13,true,(199807/200000)⟩,
   ⟨30,7,false,(625837/1000000)⟩,
   ⟨16,11,true,(111397/1000000)⟩]

theorem midRootppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpm) : midRootppmppmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmppmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmppmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpm) : boxRootppmppmpm.Holds x := by
  have hb := midRootppmppmpm_sound S hp
  have hf := factorsRootppmppmpm_sound S hp
  have b0 : Box.Holds [((160907/200000),(217863/250000)),((160907/200000),(26089/31250)),((582079/1000000),(20919/31250)),((582079/1000000),(207439/250000)),((201791/1000000),(617011/1000000)),((111397/1000000),(475701/1000000)),((134643/500000),(180341/250000)),((20887/62500),(706891/1000000)),((1334/3125),(187793/250000)),((831289/1000000),(86261/100000)),((1949/2000),1),((106291/1000000),(9681/50000)),((106291/1000000),(271839/1000000)),((188331/200000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmppmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((160907/200000),(161049/200000)),((160907/200000),(26089/31250)),((582079/1000000),(145761/250000)),((65637/100000),(657889/1000000)),((239599/1000000),(122441/500000)),((111397/1000000),(118103/1000000)),((383659/1000000),(26499/40000)),((20887/62500),(625837/1000000)),((66777/100000),(42247/62500)),((831289/1000000),(847589/1000000)),((1949/2000),1),((111397/1000000),(9681/50000)),((106291/1000000),(109537/1000000)),((199807/200000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmppmpm.drop 32).take 25) (by decide +kernel)
  exact b1

theorem terminalRootppmppmpm_checked : emptyBox polynomialsRootppmppmpm[21]! boxRootppmppmpm = true := by decide +kernel

theorem caseRootppmppmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmppmpm) : False :=
  by
  apply emptyBox_sound terminalRootppmppmpm_checked (boxRootppmppmpm_sound S hp)
  apply factorsRootppmppmpm_sound S hp
  exact List.getElem_mem (l := polynomialsRootppmppmpm) (n := 21) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
