module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmpp

/-! Exact signed and affine deductions for rootppppmppmppm. -/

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

def pathRootppppmppmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) false]

def inputRootppppmppmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppm) : inputRootppppmppmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppm) (by decide +kernel) hp))) (boxRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmppm : List SignStep := [
   .box (0,6,9) true (-8780217649/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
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
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmppm : List SFact := conclusions (initial ++ pathRootppppmppmppm) traceRootppppmppmppm

theorem signsRootppppmppmppm_checked :
    replaySigns inputRootppppmppmppm (initial ++ pathRootppppmppmppm) traceRootppppmppmppm = some tableRootppppmppmppm := by decide +kernel

theorem signsRootppppmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppm) : AllHold (SFact.Holds V) tableRootppppmppmppm :=
  S.stage_signs hp (inputRootppppmppmppm_sound S hp) signsRootppppmppmppm_checked

def seedsRootppppmppmppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 1,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 2,(148193/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,3,8) false [6],(279/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 4,(121673/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(98697/1000000)⟩ 5,(98697/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 6,(121583/1000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨357,true,(131193/1000000)⟩ 7,(131193/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨456,true,(157137/500000)⟩ 8,(157137/500000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨16,false,(752601/1000000)⟩ 9,(752601/1000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,3,5) true .box,(7008411/12500000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 10,(721/1000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 11,(674361/1000000)),
   (.cap (3,4,5) true .box,(22245274657/31250000000)),
   (.cap (3,5,8) true .box,(6921894029/10000000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000))]

def ancestorsRootppppmppmppm : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 123,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 137,
   recordAt recordsGlobalFinal 133,
   recordAt recordsRootppppmppmpp 8,
   recordAt recordsGlobalFinal 134,
   recordAt recordsRootppppmppmpp 15,
   recordAt recordsRootppppmppmpp 17,
   recordAt recordsRootppppmppmpp 24,
   recordAt recordsRootppppmppmpp 27,
   recordAt recordsRootppppmppmpp 28]

theorem seedsRootppppmppmppm_checked :
    (seedsRootppppmppmppm.all (fun (b,v) => b.check inputRootppppmppmppm tableRootppppmppmppm ancestorsRootppppmppmppm v)) = true := by decide +kernel

theorem ancestorsRootppppmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppm) : RecordsHold A ancestorsRootppppmppmppm := by
  intro i hi
  have h : i < 12 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 133
  · exact S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 8
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 134
  · exact S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 15
  · exact S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 17
  · exact S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 24
  · exact S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 27
  · exact S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppm) (by decide +kernel) hp)) 28

def stepsRootppppmppmppm : List AreaStep := [
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,33,4,22,1,28,44],⟨68,true,(12447/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [40,10,5,3,52,22,28],⟨568,true,(48391/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,0,2,false⟩) [46,33,22,13,0,4,6],⟨26,true,(123131/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [46,33,22,13,10,24,26],⟨256,true,(28837/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,1,true⟩) [49,35,31,29,1,2,3],⟨17,true,(33809/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,3,true⟩) [49,35,31,29,42,43],⟨37,false,(70941/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [49,35,31,29,47,48],⟨237,false,(288247/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,9,true⟩) [50,53,33,30,16,21,23],⟨169,true,(100643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,55,30],⟨235,true,(75337/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,8) 6)) [30,33,53],⟨358,true,(141391/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,27,14,54,56,25,57],⟨126,true,(107547/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [46,33,22,13,10,60,26],⟨256,true,(118033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [58,32,27,25,10,12,20],⟨156,true,(51411/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [51,39,38,36,9,62,11],⟨127,true,(137469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [51,39,38,36,17,64,21],⟨157,true,(49351/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,63,30],⟨235,true,(304033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [41,64,8,3,7,19,37],⟨459,true,(25669/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [45,29,18,14,64,30,34],⟨567,true,(3207/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [46,33,22,13,10,67,26],⟨256,true,(29589/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [58,32,27,25,10,12,66],⟨156,true,(102823/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [51,39,38,36,17,71,21],⟨157,true,(98703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,70,30],⟨235,true,(76089/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [35,36,69],⟨456,true,(7857/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [45,29,18,14,71,30,74],⟨567,true,(128281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [46,33,22,13,10,73,26],⟨256,true,(23679/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [48,30,76,25,65,14,72],⟨167,true,(99919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,76,30],⟨235,true,(60879/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [35,36,75],⟨456,true,(314281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [45,29,18,14,71,30,79],⟨567,true,(64141/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [46,33,22,13,10,78,26],⟨256,true,(118399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,81,30],⟨235,true,(304399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [35,36,80],⟨456,true,(157141/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [46,33,22,13,10,82,26],⟨256,true,(74/625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,84,30],⟨235,true,(761/2500)⟩⟩]

def recordsRootppppmppmppm : Array Endpoint := recordsThrough seedsRootppppmppmppm stepsRootppppmppmppm 34

theorem recordsRootppppmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppm) : RecordsHold A recordsRootppppmppmppm := by
  have hsigns := signsRootppppmppmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmppm_sound S hp) (ancestorsRootppppmppmppm_sound S hp) seedsRootppppmppmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmppm stepsRootppppmppmppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmppm stepsRootppppmppmppm 34) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmppm.drop 24).take 10) (by decide +kernel)
  exact h1

def factorsRootppppmppmppm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,58,32,27,25,0,1,56⟩,[((-5028987323/100000000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((288247/500000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,5),7,0,1,true⟩,49,35,31,29,1,2,3⟩,[((-1146968386851/31250000000000),[]),((-93/1000),[0]),((-131193/1000000),[0,3]),((-93/1000),[0,4]),((22245274657/31250000000),[0,8])]⟩,
   ⟨.endpoint (2,3,5) true 85,[((-761/2500),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (3,5,8) true 61,[((-141391/500000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,8) false 15,[((-279/1000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,5,6) false 8,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,41⟩,[((-209975679/1000000000),[]),((-270399/1000000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩]

def polynomialsRootppppmppmppm : List Polynomial := factorsRootppppmppmppm.map PhysicalFactor.polynomial

theorem factorsRootppppmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppm) : ∀ p ∈ polynomialsRootppppmppmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmppm_sound S hp) (signsRootppppmppmppm_sound S hp) (recordsRootppppmppmppm_sound S hp)
  decide +kernel

def midRootppppmppmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(307829/500000)),((2141/15625),(599997/1000000)),((92959/250000),(171459/200000)),((115743/500000),(63941/100000)),((271839/1000000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppmppm : List Cut := [
   ⟨4,11,false,(15019/25000)⟩,
   ⟨3,11,false,(563551/1000000)⟩,
   ⟨2,4,false,(307829/500000)⟩,
   ⟨6,11,false,(119091/250000)⟩,
   ⟨7,7,true,(115743/500000)⟩,
   ⟨0,6,true,(46403/125000)⟩,
   ⟨1,8,true,(271839/1000000)⟩,
   ⟨5,5,true,(2141/15625)⟩,
   ⟨0,6,true,(92959/250000)⟩]

theorem midRootppppmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppm) : midRootppppmppmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppm) : boxRootppppmppmppm.Holds x := by
  have hb := midRootppppmppmppm_sound S hp
  have hf := factorsRootppppmppmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(307829/500000)),((2141/15625),(599997/1000000)),((92959/250000),(171459/200000)),((115743/500000),(63941/100000)),((271839/1000000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmppm.drop 0).take 9) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
