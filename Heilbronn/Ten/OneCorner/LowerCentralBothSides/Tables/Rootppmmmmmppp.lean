module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmmpp

/-! Exact signed and affine deductions for rootppmmmmmppp. -/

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

def pathRootppmmmmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true,Bracket.fact (4,6,8) true,Bracket.fact (0,3,5) true]

def inputRootppmmmmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((173619/500000),(430813/500000)),((254297/1000000),(416751/500000)),((271159/1000000),(782881/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppp) : inputRootppmmmmmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppp) (by decide +kernel) hp))) (boxRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmmppp : List SignStep := [
   .box (0,6,9) true (4517942023/100000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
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
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,0,6) false),
   .plucker ⟨4,1,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) true)]

def tableRootppmmmmmppp : List SFact := conclusions (initial ++ pathRootppmmmmmppp) traceRootppmmmmmppp

theorem signsRootppmmmmmppp_checked :
    replaySigns inputRootppmmmmmppp (initial ++ pathRootppmmmmmppp) traceRootppmmmmmppp = some tableRootppmmmmmppp := by decide +kernel

theorem signsRootppmmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppp) : AllHold (SFact.Holds V) tableRootppmmmmmppp :=
  S.stage_signs hp (inputRootppmmmmmppp_sound S hp) signsRootppmmmmmppp_checked

def seedsRootppmmmmmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.floor (0,2,7) true,(28367841103/250000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.ancestor ⟨37,true,(115153/1000000)⟩ 1,(115153/1000000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 2,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(98991/1000000)⟩ 3,(98991/1000000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.ancestor ⟨237,true,(8607/62500)⟩ 4,(8607/62500)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.ancestor ⟨379,true,(70539/500000)⟩ 5,(70539/500000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,8) true [6],(279/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.ancestor ⟨17,false,(284107/500000)⟩ 6,(284107/500000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.ancestor ⟨68,false,(48793/62500)⟩ 7,(48793/62500)),
   (.cap (1,2,6) true .box,(93328168811/125000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (3,4,7) true .box,(66438880373/125000000000)),
   (.ancestor ⟨478,false,(607499/1000000)⟩ 8,(607499/1000000))]

def ancestorsRootppmmmmmppp : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsRootppmmmmmpp 72,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppmmmmmpp 66,
   recordAt recordsRootppmmmmmpp 61,
   recordAt recordsRootppmmmmmpp 60,
   recordAt recordsRootppmmmmmpp 42,
   recordAt recordsRootppmmmmmpp 83,
   recordAt recordsRootppmmmmmpp 68]

theorem seedsRootppmmmmmppp_checked :
    (seedsRootppmmmmmppp.all (fun (b,v) => b.check inputRootppmmmmmppp tableRootppmmmmmppp ancestorsRootppmmmmmppp v)) = true := by decide +kernel

theorem ancestorsRootppmmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppp) : RecordsHold A ancestorsRootppmmmmmppp := by
  intro i hi
  have h : i < 9 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 72
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 66
  · exact S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 61
  · exact S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 60
  · exact S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 42
  · exact S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 83
  · exact S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppp) (by decide +kernel) hp)) 68

def stepsRootppmmmmmppp : List AreaStep := [
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,19,12,6,3,16,31],⟨127,true,(94713/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [34,18,15,38,30,7,33],⟨78,false,(29841/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [35,22,19,16,0,1,3],⟨17,true,(188873/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [37,26,24,23,32,39],⟨68,false,(780653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [15,40,10],⟨16,true,(374873/1000000)⟩⟩]

def recordsRootppmmmmmppp : Array Endpoint := recordsThrough seedsRootppmmmmmppp stepsRootppmmmmmppp 5

theorem recordsRootppmmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppp) : RecordsHold A recordsRootppmmmmmppp := by
  have hsigns := signsRootppmmmmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmmppp_sound S hp) (ancestorsRootppmmmmmppp_sound S hp) seedsRootppmmmmmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmmppp stepsRootppmmmmmppp 5) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmmmppp.drop 0).take 5) (by decide +kernel)
  exact h0

def factorsRootppmmmmmppp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,3,1),7,1,3,true⟩,27,11,40,9,1,0,0⟩,[((19669/25000),[0]),((-10997/12500),[0,8]),((10997/12500),[2,8]),((-10997/12500),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,0,1,false⟩,28,15,40,10,0,28,0⟩,[((1788150762712054629/6250000000000000000),[]),((188873/1000000),[0,6]),((-1885534623/2500000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,35,22,19,16,0,1,3⟩,[((-22547555437473/500000000000000),[]),((-93/1000),[0]),((-70539/500000),[0,1]),((428341832661/500000000000),[0,8]),((-8607/62500),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(3,4,7),6,0,2,false⟩,36,23,21,20,4,5,6⟩,[((-895399143015364371419/31250000000000000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((66438880373/125000000000),[1,7]),((-93/1000),[1,9])]⟩,
   ⟨.endpoint (0,1,7) false 29,[((284107/500000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (2,3,8) false 17,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 25,[((-279/1000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 13,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) false 15,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,5) true 8,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 42,[((-374873/1000000),[]),(1,[0,6])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (0,3,4,1) [5,6,7] false) true,[((-2/91),[]),(1,[0,3]),((-1),[2,3])]⟩]

def polynomialsRootppmmmmmppp : List Polynomial := factorsRootppmmmmmppp.map PhysicalFactor.polynomial

theorem factorsRootppmmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppp) : ∀ p ∈ polynomialsRootppmmmmmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmmppp_sound S hp) (signsRootppmmmmmppp_sound S hp) (recordsRootppmmmmmppp_sound S hp)
  decide +kernel

def midRootppmmmmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((173619/500000),(430813/500000)),((254297/1000000),(416751/500000)),((271159/1000000),(782881/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmmmmmppp : Box := [((347/500),(219801/250000)),((104617/250000),(875661/1000000)),((93/250),(427053/500000)),((204847/500000),(875661/1000000)),((105773/1000000),(617011/1000000)),((132347/1000000),(599997/1000000)),((42637/100000),(171459/200000)),((349071/1000000),(430813/500000)),((31793/125000),(95161/125000)),((271159/1000000),(38759/50000)),((356243/500000),1),((21241/200000),(9588/15625)),((105773/1000000),(227731/500000)),((837167/1000000),1)]

def cutsRootppmmmmmppp : List Cut := [
   ⟨11,0,true,(347/500)⟩,
   ⟨7,3,true,(409631/1000000)⟩,
   ⟨7,13,true,(83653/100000)⟩,
   ⟨14,6,true,(106527/250000)⟩,
   ⟨4,8,false,(818753/1000000)⟩,
   ⟨10,5,true,(33081/250000)⟩,
   ⟨6,8,false,(801189/1000000)⟩,
   ⟨16,2,false,(85477/100000)⟩,
   ⟨0,9,false,(390203/500000)⟩,
   ⟨1,8,false,(95161/125000)⟩,
   ⟨3,7,true,(174403/500000)⟩,
   ⟨5,1,false,(437919/500000)⟩,
   ⟨8,9,false,(193807/250000)⟩,
   ⟨15,3,false,(437919/500000)⟩,
   ⟨16,2,false,(854667/1000000)⟩,
   ⟨3,7,true,(174529/500000)⟩,
   ⟨9,11,true,(13273/125000)⟩,
   ⟨5,1,false,(875749/1000000)⟩,
   ⟨7,0,false,(879241/1000000)⟩,
   ⟨7,13,true,(209279/250000)⟩,
   ⟨13,4,true,(105773/1000000)⟩,
   ⟨14,6,true,(426359/1000000)⟩,
   ⟨8,9,false,(38759/50000)⟩,
   ⟨10,5,true,(132347/1000000)⟩,
   ⟨15,3,false,(875749/1000000)⟩,
   ⟨16,2,false,(170829/200000)⟩,
   ⟨2,8,true,(63583/250000)⟩,
   ⟨9,11,true,(53097/500000)⟩,
   ⟨12,12,true,(105773/1000000)⟩,
   ⟨5,1,false,(875661/1000000)⟩,
   ⟨7,0,false,(439609/500000)⟩,
   ⟨7,3,true,(204847/500000)⟩,
   ⟨7,13,true,(837153/1000000)⟩,
   ⟨14,6,true,(42637/100000)⟩,
   ⟨15,3,false,(875661/1000000)⟩,
   ⟨16,2,false,(21353/25000)⟩,
   ⟨2,8,true,(31793/125000)⟩,
   ⟨3,7,true,(349071/1000000)⟩,
   ⟨9,11,true,(21241/200000)⟩,
   ⟨7,0,false,(219801/250000)⟩,
   ⟨7,13,true,(837167/1000000)⟩,
   ⟨16,2,false,(427053/500000)⟩]

theorem midRootppmmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppp) : midRootppmmmmmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppp) : boxRootppmmmmmppp.Holds x := by
  have hb := midRootppmmmmmppp_sound S hp
  have hf := factorsRootppmmmmmppp_sound S hp
  have b0 : Box.Holds [((347/500),(439609/500000)),((104617/250000),(875661/1000000)),((93/250),(170829/200000)),((204847/500000),(875749/1000000)),((105773/1000000),(617011/1000000)),((132347/1000000),(599997/1000000)),((426359/1000000),(171459/200000)),((174529/500000),(430813/500000)),((63583/250000),(95161/125000)),((271159/1000000),(38759/50000)),((356243/500000),1),((53097/500000),(9588/15625)),((105773/1000000),(227731/500000)),((209279/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmmppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(219801/250000)),((104617/250000),(875661/1000000)),((93/250),(427053/500000)),((204847/500000),(875661/1000000)),((105773/1000000),(617011/1000000)),((132347/1000000),(599997/1000000)),((42637/100000),(171459/200000)),((349071/1000000),(430813/500000)),((31793/125000),(95161/125000)),((271159/1000000),(38759/50000)),((356243/500000),1),((21241/200000),(9588/15625)),((105773/1000000),(227731/500000)),((837167/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmmmmmppp.drop 32).take 10) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
