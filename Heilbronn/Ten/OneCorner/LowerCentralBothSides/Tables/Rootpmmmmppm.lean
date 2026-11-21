module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmmmpp

/-! Exact signed and affine deductions for rootpmmmmppm. -/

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

def pathRootpmmmmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) false,Bracket.fact (1,7,8) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,4,7) false]

def inputRootpmmmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(29193/50000)),((94969/500000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((317131/1000000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(471189/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppm) : inputRootpmmmmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmmmppm) (by decide +kernel) hp))) (boxRootpmmmmpp_sound S (scope_sound (earlier := pathRootpmmmmpp) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmmmppm : List SignStep := [
   .box (0,6,9) true (10903188821/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (4381259439/125000000000),
   .box (3,5,9) false (1094213877/100000000000),
   .box (4,5,8) true (26339679877/500000000000),
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 2 8 true ⟨(0,6,7),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,7),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],0,Bracket.fact (7,9,0) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (166052185937/250000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,4,5) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) true),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,5,9) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmmmppm : List SFact := conclusions (initial ++ pathRootpmmmmppm) traceRootpmmmmppm

theorem signsRootpmmmmppm_checked :
    replaySigns inputRootpmmmmppm (initial ++ pathRootpmmmmppm) traceRootpmmmmppm = some tableRootpmmmmppm := by decide +kernel

theorem signsRootpmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppm) : AllHold (SFact.Holds V) tableRootpmmmmppm :=
  S.stage_signs hp (inputRootpmmmmppm_sound S hp) signsRootpmmmmppm_checked

def seedsRootpmmmmppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.floor (0,1,8) false,(188168621329/500000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9729381/62500000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,7,9) true [],(93/1000)),
   (.floor (0,8,9) true,(190398670623/500000000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,8) false [7],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,7) true [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (5,6,9) true [7],(279/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,4,6) false .box,(19672243749/25000000000)),
   (.cap (0,6,8) false .box,(373466723057/500000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,8) false .box,(150718273047/250000000000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.cap (3,7,8) true .box,(52854743469/100000000000))]

def ancestorsRootpmmmmppm : Array Endpoint := #[
   ]

theorem seedsRootpmmmmppm_checked :
    (seedsRootpmmmmppm.all (fun (b,v) => b.check inputRootpmmmmppm tableRootpmmmmppm ancestorsRootpmmmmppm v)) = true := by decide +kernel

def stepsRootpmmmmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,4) 7)) [45,29,9],⟨27,false,(693439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,6) 7)) [46,37,9],⟨67,false,(60089/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [48,27,18],⟨126,false,(2168/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [49,37,21],⟨147,false,(262429/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [55,35,40],⟨368,false,(85637/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 6 7 8)) [35,16,40,13,36,15,55],⟨126,true,(20299/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [42,13,25,27,22,28,52],⟨168,true,(103003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,36,6,62,1,32,48],⟨68,true,(20711/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 1 6 7)) [2,43,21,12,3,42,50],⟨67,true,(65723/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,6,9,1) [5,7] false)) [44],⟨69,true,(171651/500000)⟩⟩]

def recordsRootpmmmmppm : Array Endpoint := recordsThrough seedsRootpmmmmppm stepsRootpmmmmppm 10

theorem recordsRootpmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppm) : RecordsHold A recordsRootpmmmmppm := by
  have hsigns := signsRootpmmmmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmmmppm_sound S hp) records_empty seedsRootpmmmmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmmmppm stepsRootpmmmmppm 10) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmmmppm.drop 0).take 10) (by decide +kernel)
  exact h0

def factorsRootpmmmmppm : List PhysicalFactor := [
   ⟨.quadArea (6,7,1,0) true (.original (.scalar 57)) [5] 21 64 2 3,[((-6112239/500000000),[]),((-15189/100000),[0,6]),((60089/100000),[0,8]),((15189/100000),[6,9]),((-15189/100000),[7,8])]⟩,
   ⟨.quadArea (8,6,1,0) true (.original (.scalar 47)) [5] 62 63 4 2,[((-2133295133/200000000000),[]),((373466723057/500000000000),[0,6]),((-1045285951/3906250000),[0,10]),((-1045285951/3906250000),[6,11]),((1045285951/3906250000),[7,10])]⟩,
   ⟨.quadArea (2,3,4,1) false (.original (.scalar 51)) [6,7] 26 13 14 17,[((-17783453031495748443/390625000000000000000),[]),((-30655488843/250000000000),[0]),((-155344511157/250000000000),[0,1]),((93/125),[0,3]),((93/125),[1]),((-30655488843/250000000000),[1,2])]⟩,
   ⟨.endpoint (3,4,8) true 54,[((-240130492443/500000000000),[]),(1,[2,3]),((-1),[2,10]),((-1),[3,11]),(1,[10]),(1,[11])]⟩,
   ⟨.endpoint (3,7,8) true 55,[((52854743469/100000000000),[]),(1,[2,8]),((-1),[2,10]),((-1),[8,11]),((-1),[9]),(1,[9,10]),(1,[11])]⟩,
   ⟨.endpoint (3,6,8) true 60,[((85637/250000),[]),(1,[2,6]),((-1),[2,10]),((-1),[6,11]),((-1),[7]),(1,[7,10]),(1,[11])]⟩,
   ⟨.endpoint (1,4,7) false 59,[((262429/500000),[]),((-1),[0,3]),(1,[0,8]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,2,7) true 56,[((693439/1000000),[]),((-1),[1,9])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 28,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 27,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 33,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 31,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (2,6,8) false 32,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,9) true 34,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,6,7) false 35,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (3,6,8) true 36,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,9) false 38,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,7) true 15,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,4,9) true 20,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 23,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 24,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 21,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 62,[((-103003/1000000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,4,7) false 9,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,1,7) false 3,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,7,9) true 11,[((-93/1000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,7) false 10,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,6,9) true 65,[((-171651/500000),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (5,6,9) true 39,[((-279/1000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (6,7,8) true 40,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,7,9) false 41,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 42,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (4,1,0,2,8) true true (.original (.scalar 53)),[((-1023/1000),[0,1]),((150718273047/250000000000),[0,3]),((105031726953/250000000000),[0,10]),((1023/1000),[1]),((105031726953/250000000000),[3,11]),((-105031726953/250000000000),[10])]⟩,
   ⟨.relation (.quad (0,7,9,1) [5] false) true,[((-449/1000),[]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,3,9,7) [6] false) true,[((-449/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,12]),((-1),[8,13]),(1,[9,12]),(1,[13])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.quadSupport (2,6,1,0) false (.original (.scalar 58)) [5] (.opposite [5] [5] 12),[((279/250),[0,1]),((-2639/6250),[1,7])]⟩,
   ⟨.quadSupport (6,7,1,0) true (.original (.scalar 57)) [5] (.opposite [5] [5] 12),[((51511/100000),[0,6]),((60089/100000),[0,8]),((-51511/100000),[6,9]),((51511/100000),[7,8])]⟩,
   ⟨.quadSupport (1,0,7,9) true (.original (.scalar 44)) [5] (.standard 0),[((-866892193/6250000000),[0,8]),((2697/5000),[8,13]),((-2697/5000),[9,12])]⟩,
   ⟨.quadSupport (2,3,4,1) false (.original (.scalar 51)) [6,7] (.standard 1),[((-57067488843/250000000000),[0]),((-155344511157/250000000000),[0,1]),((53103/62500),[0,3]),((53103/62500),[1]),((-57067488843/250000000000),[1,2])]⟩,
   ⟨.quadSupport (3,4,1,2) true (.original (.scalar 51)) [6,7] (.opposite [6] [7] 12),[((-123655488843/250000000000),[]),((123655488843/250000000000),[0]),((-279/250),[0,1]),((155344511157/250000000000),[0,3]),((279/250),[1]),((123655488843/250000000000),[2,3])]⟩,
   ⟨.quadSupport (2,8,4,1) false (.original (.scalar 53)) [7] (.opposite [7] [7] 12),[((-150718273047/250000000000),[0,1]),((279/250),[0,3]),((-128281726953/250000000000),[0,10]),((279/250),[1]),((-128281726953/250000000000),[1,11])]⟩]

def polynomialsRootpmmmmppm : List Polynomial := factorsRootpmmmmppm.map PhysicalFactor.polynomial

theorem factorsRootpmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppm) : ∀ p ∈ polynomialsRootpmmmmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmmmppm_sound S hp) (signsRootpmmmmppm_sound S hp) (recordsRootpmmmmppm_sound S hp)
  decide +kernel

def midRootpmmmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(29193/50000)),((94969/500000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((317131/1000000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(471189/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(519197/1000000)),((9581/50000),(599997/1000000)),((221773/500000),(171459/200000)),((37733/200000),(77233/100000)),((317131/1000000),(31977/50000)),((279529/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(471189/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmmmppm : List Cut := [
   ⟨29,5,true,(190237/1000000)⟩,
   ⟨21,9,true,(279529/1000000)⟩,
   ⟨13,4,false,(519783/1000000)⟩,
   ⟨31,6,true,(221773/500000)⟩,
   ⟨40,7,false,(77233/100000)⟩,
   ⟨29,5,true,(9581/50000)⟩,
   ⟨13,4,false,(519197/1000000)⟩]

theorem midRootpmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppm) : midRootpmmmmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmmmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmmmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppm) : boxRootpmmmmppm.Holds x := by
  have hb := midRootpmmmmppm_sound S hp
  have hf := factorsRootpmmmmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(519197/1000000)),((9581/50000),(599997/1000000)),((221773/500000),(171459/200000)),((37733/200000),(77233/100000)),((317131/1000000),(31977/50000)),((279529/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(471189/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmmmppm.drop 0).take 7) (by decide +kernel)
  exact b0

def combinationRootpmmmmppm : Combination := ⟨[.coordinate 11 true,.coordinate 13 false,.coordinate 9 false,.physical 36,.coordinate 0 true,.coordinate 10 false,.coordinate 12 false,.coordinate 8 true,.coordinate 0 false,.coordinate 1 false,.coordinate 9 true,.coordinate 10 true,.coordinate 7 false,.physical 35,.coordinate 1 true,.coordinate 6 true,.physical 37,.coordinate 2 true,.coordinate 7 true,.coordinate 3 true,.coordinate 8 false,.coordinate 12 true,.coordinate 2 false,.coordinate 6 false,.coordinate 11 false,.coordinate 13 true,.coordinate 3 false,.physical 25,.physical 10,.physical 3,.physical 15,.physical 20,.physical 14,.physical 17,.physical 5,.physical 18,.physical 11,.physical 7,.physical 4,.physical 22,.physical 27,.physical 19,.physical 6,.physical 12,.physical 21,.physical 32,.physical 23,.physical 26,.physical 30,.physical 24,.physical 28,.physical 34,.physical 16,.physical 33,.physical 45,.physical 46,.physical 0,.physical 1,.physical 39,.physical 47,.physical 48,.physical 2,.physical 49,.physical 50,.physical 41,.physical 42,.physical 43,.physical 44,.physical 8,.physical 9,.physical 38],
   [(1,[0,1]),
    (37,[2,3]),
    (1,[4,4,5]),
    (27,[4,4,6]),
    (5,[4,7,8]),
    (6,[4,7,9]),
    (53,[4,6,10]),
    (11,[4,6,11]),
    (7,[4,12,13]),
    (6,[2,4,13]),
    (3,[4,6,13]),
    (5,[1,14,15]),
    (2,[10,14,16]),
    (9,[1,5,14]),
    (4,[1,13,14]),
    (11,[5,17,18]),
    (8,[6,12,17]),
    (1,[5,18,19]),
    (1,[1,7,19]),
    (1,[1,10,19]),
    (4,[0,9,19]),
    (14,[1,8,15]),
    (5,[1,15,20]),
    (7,[2,3,15]),
    (7,[1,5,15]),
    (33,[6,15,16]),
    (12,[7,8,18]),
    (7,[5,7,18]),
    (7,[5,18,21]),
    (7,[1,8,18]),
    (2,[1,9,18]),
    (18,[13,18,22]),
    (6,[0,7,23]),
    (2,[0,6,7]),
    (4,[0,1,7]),
    (9,[1,7,8]),
    (13,[3,7,12]),
    (2,[1,5,7]),
    (8,[10,21,23]),
    (13,[5,10,23]),
    (1,[6,10,13]),
    (10,[10,13,16]),
    (4,[11,16,21]),
    (2,[11,13,22]),
    (1,[11,16,23]),
    (11,[11,12,16]),
    (1,[2,11,13]),
    (1,[11,16,16]),
    (4,[0,8,21]),
    (10,[0,9,21]),
    (8,[0,8,23]),
    (9,[0,9,9]),
    (1,[0,9,22]),
    (3,[0,9,23]),
    (2,[0,3,9]),
    (4,[0,3,20]),
    (10,[0,3,24]),
    (2,[8,21,23]),
    (1,[2,3,21]),
    (4,[3,9,25]),
    (7,[3,12,25]),
    (5,[13,16,25]),
    (2,[8,9,23]),
    (9,[2,8,9]),
    (1,[5,8,9]),
    (2,[1,8,9]),
    (12,[5,8,23]),
    (12,[3,8,20]),
    (1,[2,9,9]),
    (6,[6,9,16]),
    (4,[3,12,26]),
    (3,[3,5,12]),
    (15,[1,12,13]),
    (22,[6,16,20]),
    (1,[16,16,20]),
    (7,[2,3,5]),
    (2,[1,5,13]),
    (5,[6,13,24]),
    (3,[19,27]),
    (8,[15,27]),
    (6,[7,27]),
    (13,[9,27]),
    (29,[24,27]),
    (17,[6,27]),
    (27,[12,28]),
    (2,[20,28]),
    (2,[1,29]),
    (17,[18,30]),
    (4,[10,30]),
    (32,[31]),
    (19,[4,31]),
    (5,[7,31]),
    (96,[10,31]),
    (5,[21,31]),
    (5,[23,31]),
    (2,[12,31]),
    (9,[17,32]),
    (7,[11,32]),
    (5,[21,32]),
    (30,[25,32]),
    (7,[8,32]),
    (4,[26,32]),
    (5,[21,33]),
    (8,[8,33]),
    (1,[22,33]),
    (25,[1,34]),
    (13,[4,35]),
    (1,[17,35]),
    (13,[10,36]),
    (1,[11,36]),
    (6,[21,36]),
    (40,[24,36]),
    (3,[3,37]),
    (4,[1,38]),
    (1,[3,39]),
    (26,[15,40]),
    (28,[18,40]),
    (13,[23,41]),
    (2,[1,42]),
    (42,[43]),
    (1,[17,43]),
    (16,[15,43]),
    (6,[11,43]),
    (15,[8,43]),
    (4,[26,43]),
    (31,[24,43]),
    (4,[18,44]),
    (18,[23,44]),
    (7,[3,45]),
    (44,[46]),
    (11,[14,46]),
    (8,[17,46]),
    (5,[19,46]),
    (5,[11,46]),
    (4,[24,46]),
    (27,[6,46]),
    (6,[17,47]),
    (5,[15,47]),
    (1,[11,47]),
    (97,[25,47]),
    (100,[8,47]),
    (1,[9,47]),
    (11,[3,48]),
    (5,[7,49]),
    (2,[13,50]),
    (9,[51]),
    (4,[4,51]),
    (18,[14,51]),
    (31,[17,51]),
    (5,[19,51]),
    (7,[7,51]),
    (4,[2,51]),
    (7,[5,51]),
    (1,[22,52]),
    (22,[6,52]),
    (17,[9,53]),
    (5,[22,53]),
    (12,[1,54]),
    (24,[1,55]),
    (57,[1,56]),
    (17,[1,57]),
    (7,[4,58]),
    (3,[15,58]),
    (4,[18,58]),
    (6,[11,58]),
    (33,[3,59]),
    (14,[1,60]),
    (9,[1,61]),
    (8,[1,62]),
    (2,[1,63]),
    (5,[6,64]),
    (9,[4,65]),
    (2,[14,65]),
    (5,[19,65]),
    (13,[12,65]),
    (7,[5,65]),
    (31,[0,66]),
    (7,[11,67]),
    (5,[20,67]),
    (1,[11,68]),
    (1,[6,69]),
    (4,[1,70])]⟩

theorem terminalRootpmmmmppm_checked : combinationRootpmmmmppm.check polynomialsRootpmmmmppm boxRootpmmmmppm = true := by decide +kernel

theorem caseRootpmmmmppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmmmppm) : False :=
  Combination.false_of_check (boxRootpmmmmppm_sound S hp) (factorsRootpmmmmppm_sound S hp) terminalRootpmmmmppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
