module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmppmp

/-! Exact signed and affine deductions for rootppmppmpp. -/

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

def pathRootppmppmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) false,Bracket.fact (4,5,7) true,Bracket.fact (2,6,7) true]

def inputRootppmppmpp : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((155543/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((68713/250000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpp) : inputRootppmppmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmpp) (by decide +kernel) hp))) (boxRootppmppmp_sound S (scope_sound (earlier := pathRootppmppmp) (later := pathRootppmppmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppmppmpp : List SignStep := [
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
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,6) false)]

def tableRootppmppmpp : List SFact := conclusions (initial ++ pathRootppmppmpp) traceRootppmppmpp

theorem signsRootppmppmpp_checked :
    replaySigns inputRootppmppmpp (initial ++ pathRootppmppmpp) traceRootppmppmpp = some tableRootppmppmpp := by decide +kernel

theorem signsRootppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpp) : AllHold (SFact.Holds V) tableRootppmppmpp :=
  S.stage_signs hp (inputRootppmppmpp_sound S hp) signsRootppmppmpp_checked

def seedsRootppmppmpp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 0,(7339/40000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 1,(124879/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (3,4,5) true [6,7],(347/500)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [6],(279/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cap (0,1,2) false .box,(765490255929/1000000000000)),
   (.cap (0,2,3) true .box,(765490255929/1000000000000)),
   (.cap (0,2,7) true .box,(75471732903/100000000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 2,(721/1000)),
   (.cap (1,3,4) true .box,(151134733553/250000000000)),
   (.cap (2,3,4) true .box,(155289753129/250000000000)),
   (.ancestor ⟨245,false,(688923/1000000)⟩ 3,(688923/1000000)),
   (.cap (3,4,5) true .box,(87108971777/125000000000))]

def ancestorsRootppmppmpp : Array Endpoint := #[
   recordAt recordsGlobalFinal 123,
   recordAt recordsGlobalFinal 130,
   recordAt recordsRootppmppmp 14,
   recordAt recordsRootppmppmp 11]

theorem seedsRootppmppmpp_checked :
    (seedsRootppmppmpp.all (fun (b,v) => b.check inputRootppmppmpp tableRootppmppmpp ancestorsRootppmppmpp v)) = true := by decide +kernel

theorem ancestorsRootppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpp) : RecordsHold A ancestorsRootppmppmpp := by
  intro i hi
  have h : i < 4 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmpp) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmpp) (by decide +kernel) hp)) 130
  · exact S.area_record (recordsRootppmppmp_sound S (scope_sound (earlier := pathRootppmppmp) (later := pathRootppmppmpp) (by decide +kernel) hp)) 14
  · exact S.area_record (recordsRootppmppmp_sound S (scope_sound (earlier := pathRootppmppmp) (later := pathRootppmppmpp) (by decide +kernel) hp)) 11

def stepsRootppmppmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [36,21,27],⟨357,false,(63859/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,4,5,6,7⟩)) [21,23,20,25,37],⟨346,true,(71633/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,9⟩)) [22,7,20,8,31],⟨459,true,(1579/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [5,13,19,1,6,12,32],⟨67,true,(70053/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,5))) [34,16,20],⟨245,true,(197719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,5))) [34,35,20],⟨235,false,(616083/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [28,11,4,3,40,15,19],⟨567,true,(49361/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [33,21,14,13,32,34],⟨237,false,(23789/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [33,21,14,13,11,16,41],⟨257,true,(114013/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [44,25,19,17,29,30],⟨26,false,(644103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [36,27,24,21,34,42],⟨237,false,(268793/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [45,4,10],⟨27,true,(300013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [47,19,25],⟨236,false,(175793/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [23,25,43],⟨357,true,(142361/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [5,13,19,1,48,12,32],⟨67,true,(142817/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [28,11,4,3,51,15,19],⟨567,true,(24763/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,2,3,true⟩) [46,18,9,4,29,49],⟨235,false,(297601/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [47,25,19,17,29,30],⟨26,false,(631201/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [36,27,50,21,34,53],⟨237,false,(1337/2500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [55,19,25],⟨236,false,(218/625)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [23,25,52],⟨357,true,(71263/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,2,3,true⟩) [54,18,9,4,29,56],⟨235,false,(59131/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [55,25,19,17,29,30],⟨26,false,(630501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,1,true⟩) [36,27,57,21,1,2,3],⟨17,true,(96833/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [36,27,57,21,34,58],⟨237,false,(13357/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [61,19,25],⟨236,false,(8707/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,2,3,true⟩) [59,18,9,4,29,62],⟨235,false,(1847/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [61,25,19,17,29,30],⟨26,false,(63037/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [36,27,57,21,34,63],⟨237,false,(133561/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [65,19,25],⟨236,false,(87061/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,2,3,true⟩) [64,18,9,4,29,66],⟨235,false,(590999/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [65,25,19,17,29,30],⟨26,false,(630361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [36,27,57,21,34,67],⟨237,false,(534239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [69,19,25],⟨236,false,(348239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,2,3,true⟩) [68,18,9,4,29,70],⟨235,false,(147749/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,5,false⟩) [69,25,19,17,16,37],⟨356,false,(311269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [36,27,57,21,34,71],⟨237,false,(267119/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [73,25,19,17,0,1,60],⟨16,true,(266757/1000000)⟩⟩]

def recordsRootppmppmpp : Array Endpoint := recordsThrough seedsRootppmppmpp stepsRootppmppmpp 38

theorem recordsRootppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpp) : RecordsHold A recordsRootppmppmpp := by
  have hsigns := signsRootppmppmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmppmpp_sound S hp) (ancestorsRootppmppmpp_sound S hp) seedsRootppmppmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmppmpp stepsRootppmppmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmppmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmppmpp stepsRootppmppmpp 38) :=
    S.run_area hsigns h0 (ss := (stepsRootppmppmpp.drop 24).take 14) (by decide +kernel)
  exact h1

def factorsRootppmppmpp : List PhysicalFactor := [
   ⟨.endpoint (3,5,6) false 72,[((311269/1000000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,4,7) true 21,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,5) true 20,[((153/500),[]),((-1),[2,3]),(1,[2,4]),(1,[3,5]),((-1),[4]),((-1),[5])]⟩,
   ⟨.endpoint (3,4,6) true 38,[((428367/500000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 26,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,5,9) false 39,[((-1579/10000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,7) true 13,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 74,[((-266757/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) true 9,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩]

def polynomialsRootppmppmpp : List Polynomial := factorsRootppmppmpp.map PhysicalFactor.polynomial

theorem factorsRootppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpp) : ∀ p ∈ polynomialsRootppmppmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmppmpp_sound S hp) (signsRootppmppmpp_sound S hp) (recordsRootppmppmpp_sound S hp)
  decide +kernel

def midRootppmppmpp : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((155543/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((68713/250000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

def boxRootppmppmpp : Box := [((145207/250000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(96299/250000)),((46647/125000),(23999/62500)),((155543/1000000),(40029/250000)),((106291/1000000),(110873/1000000)),((304891/1000000),(834581/1000000)),((63777/200000),(701777/1000000)),((68713/250000),(373209/500000)),((103591/200000),(86261/100000)),((356243/500000),1),((106291/1000000),(136549/250000)),((106291/1000000),(41461/200000)),((417837/500000),1)]

def cutsRootppmppmpp : List Cut := [
   ⟨2,2,false,(96299/250000)⟩,
   ⟨2,3,false,(23999/62500)⟩,
   ⟨2,4,false,(40029/250000)⟩,
   ⟨2,5,false,(110873/1000000)⟩,
   ⟨5,12,false,(41461/200000)⟩,
   ⟨7,0,true,(145207/250000)⟩,
   ⟨4,11,false,(136549/250000)⟩,
   ⟨3,6,false,(834581/1000000)⟩,
   ⟨8,6,true,(304891/1000000)⟩,
   ⟨1,8,false,(373209/500000)⟩,
   ⟨0,7,false,(701777/1000000)⟩,
   ⟨6,9,true,(103591/200000)⟩]

theorem midRootppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpp) : midRootppmppmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmppmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmppmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmpp) : boxRootppmppmpp.Holds x := by
  have hb := midRootppmppmpp_sound S hp
  have hf := factorsRootppmppmpp_sound S hp
  have b0 : Box.Holds [((145207/250000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(96299/250000)),((46647/125000),(23999/62500)),((155543/1000000),(40029/250000)),((106291/1000000),(110873/1000000)),((304891/1000000),(834581/1000000)),((63777/200000),(701777/1000000)),((68713/250000),(373209/500000)),((103591/200000),(86261/100000)),((356243/500000),1),((106291/1000000),(136549/250000)),((106291/1000000),(41461/200000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmppmpp.drop 0).take 12) (by decide +kernel)
  exact b0

theorem terminalRootppmppmpp_checked : emptyBox polynomialsRootppmppmpp[9]! boxRootppmppmpp = true := by decide +kernel

theorem caseRootppmppmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmppmpp) : False :=
  by
  apply emptyBox_sound terminalRootppmppmpp_checked (boxRootppmppmpp_sound S hp)
  apply factorsRootppmppmpp_sound S hp
  exact List.getElem_mem (l := polynomialsRootppmppmpp) (n := 9) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
