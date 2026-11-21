module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmpp

/-! Exact signed and affine deductions for rootppppmppm. -/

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

def pathRootppppmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false]

def inputRootppppmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((109079/500000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppm) : inputRootppppmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppm) (by decide +kernel) hp))) (boxRootppppmpp_sound S (scope_sound (earlier := pathRootppppmpp) (later := pathRootppppmppm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppm : List SignStep := [
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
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
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppm : List SFact := conclusions (initial ++ pathRootppppmppm) traceRootppppmppm

theorem signsRootppppmppm_checked :
    replaySigns inputRootppppmppm (initial ++ pathRootppppmppm) traceRootppppmppm = some tableRootppppmppm := by decide +kernel

theorem signsRootppppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppm) : AllHold (SFact.Holds V) tableRootppppmppm :=
  S.stage_signs hp (inputRootppppmppm_sound S hp) signsRootppppmppm_checked

def seedsRootppppmppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(57615855037/500000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.ancestor ⟨79,true,(94601/1000000)⟩ 2,(94601/1000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 3,(148193/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 4,(37697/250000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 5,(121673/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.ancestor ⟨245,true,(162063/1000000)⟩ 6,(162063/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,5) true .box,(527660761683/1000000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 7,(721/1000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨347,false,(423169/1000000)⟩ 8,(423169/1000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000))]

def ancestorsRootppppmppm : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppppmpp 18,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 126,
   recordAt recordsGlobalFinal 133,
   recordAt recordsRootppppmpp 20,
   recordAt recordsRootppppmpp 19,
   recordAt recordsRootppppmpp 17]

theorem seedsRootppppmppm_checked :
    (seedsRootppppmppm.all (fun (b,v) => b.check inputRootppppmppm tableRootppppmppm ancestorsRootppppmppm v)) = true := by decide +kernel

theorem ancestorsRootppppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppm) : RecordsHold A ancestorsRootppppmppm := by
  intro i hi
  have h : i < 9 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppppmpp_sound S (scope_sound (earlier := pathRootppppmpp) (later := pathRootppppmppm) (by decide +kernel) hp)) 18
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppm) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppm) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppm) (by decide +kernel) hp)) 133
  · exact S.area_record (recordsRootppppmpp_sound S (scope_sound (earlier := pathRootppppmpp) (later := pathRootppppmppm) (by decide +kernel) hp)) 20
  · exact S.area_record (recordsRootppppmpp_sound S (scope_sound (earlier := pathRootppppmpp) (later := pathRootppppmppm) (by decide +kernel) hp)) 19
  · exact S.area_record (recordsRootppppmpp_sound S (scope_sound (earlier := pathRootppppmpp) (later := pathRootppppmppm) (by decide +kernel) hp)) 17

def stepsRootppppmppm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [26,1,17,6,46],⟨37,true,(112373/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,1,3,false⟩) [40,12,7,3,41,46],⟨135,false,(47183/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [40,12,7,3,42,46],⟨235,false,(674361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [40,12,7,3,52,17,26],⟨357,true,(131193/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [46,25,16,13,40,41],⟨16,false,(752601/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [47,31,20,17,41,45],⟨37,false,(742613/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [47,31,20,17,46,49],⟨237,false,(297859/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [47,31,20,17,12,24,27],⟨257,true,(131939/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [48,36,23,20,18,32,35],⟨378,true,(1257/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [54,33,28,25,42,43],⟨26,false,(316533/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [54,33,28,25,46,12],⟨126,false,(509311/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [58,34,29,25,0,1,4],⟨16,true,(51317/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [58,34,29,25,44,57],⟨67,false,(127537/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [58,34,29,25,12,15,21],⟨156,true,(6351/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,1,true⟩) [51,39,38,36,2,63,5],⟨17,true,(1954/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [51,39,38,36,19,65,22],⟨157,true,(24631/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,29,17,8,66,25,57],⟨126,true,(5841/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [58,34,29,25,12,15,67],⟨156,true,(51239/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [51,39,38,36,11,68,14],⟨127,true,(135381/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [51,39,38,36,19,69,22],⟨157,true,(98651/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [54,33,28,25,70,17,71],⟨167,true,(12453/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [58,34,29,25,12,15,71],⟨156,true,(51249/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [51,39,38,36,19,73,22],⟨157,true,(49327/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,34,6,72,1,29,46],⟨67,true,(787/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [40,12,7,3,75,72,29],⟨567,true,(97753/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [58,34,29,25,12,15,74],⟨156,true,(102499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [51,39,38,36,19,77,22],⟨157,true,(19731/200000)⟩⟩]

def recordsRootppppmppm : Array Endpoint := recordsThrough seedsRootppppmppm stepsRootppppmppm 27

theorem recordsRootppppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppm) : RecordsHold A recordsRootppppmppm := by
  have hsigns := signsRootppppmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppm_sound S hp) (ancestorsRootppppmppm_sound S hp) seedsRootppppmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppm stepsRootppppmppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppm stepsRootppppmppm 27) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppm.drop 24).take 3) (by decide +kernel)
  exact h1

def factorsRootppppmppm : List PhysicalFactor := [
   ⟨.endpoint (2,6,9) true 30,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (4,6,7) false 36,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 37,[((-279/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,7) true 17,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),44,0⟩,[((-21165299234541/100000000000000),[]),((-26438712421/100000000000),[0,1]),((1023/1000),[0,8]),((279/1000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),61,9⟩,[((-118656509979/500000000000),[]),((374863/1000000),[1,7]),((-194967/500000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppm : List Polynomial := factorsRootppppmppm.map PhysicalFactor.polynomial

theorem factorsRootppppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppm) : ∀ p ∈ polynomialsRootppppmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppm_sound S hp) (signsRootppppmppm_sound S hp) (recordsRootppppmppm_sound S hp)
  decide +kernel

def midRootppppmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((109079/500000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((361027/1000000),(171459/200000)),((37733/200000),(63941/100000)),((56821/250000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppm : List Cut := [
   ⟨2,7,false,(63941/100000)⟩,
   ⟨0,6,true,(5809/20000)⟩,
   ⟨1,8,false,(100449/125000)⟩,
   ⟨4,8,true,(56821/250000)⟩,
   ⟨5,6,true,(361027/1000000)⟩,
   ⟨3,9,true,(495679/1000000)⟩,
   ⟨1,8,false,(396177/500000)⟩,
   ⟨3,9,true,(248717/500000)⟩,
   ⟨1,8,false,(394999/500000)⟩,
   ⟨3,9,true,(248901/500000)⟩,
   ⟨1,8,false,(12336/15625)⟩,
   ⟨3,9,true,(12447/25000)⟩,
   ⟨1,8,false,(789399/1000000)⟩,
   ⟨3,9,true,(62237/125000)⟩,
   ⟨1,8,false,(394689/500000)⟩]

theorem midRootppppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppm) : midRootppppmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppm) : boxRootppppmppm.Holds x := by
  have hb := midRootppppmppm_sound S hp
  have hf := factorsRootppppmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((361027/1000000),(171459/200000)),((37733/200000),(63941/100000)),((56821/250000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppm.drop 0).take 15) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
