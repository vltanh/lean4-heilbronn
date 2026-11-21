module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmpp

/-! Exact signed and affine deductions for rootppppmmppp. -/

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

def pathRootppppmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) true]

def inputRootppppmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(352921/500000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppp) : inputRootppppmmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppp) (by decide +kernel) hp))) (boxRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmppp : List SignStep := [
   .box (0,5,9) true (86037429573/1000000000000),
   .box (0,6,9) true (-7811147113/50000000000),
   .box (0,7,9) true (-8274888071/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (-6335729811/1000000000000),
   .box (3,6,9) false (16677520531/200000000000),
   .box (4,5,8) true (71329139399/1000000000000),
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false)]

def tableRootppppmmppp : List SFact := conclusions (initial ++ pathRootppppmmppp) traceRootppppmmppp

theorem signsRootppppmmppp_checked :
    replaySigns inputRootppppmmppp (initial ++ pathRootppppmmppp) traceRootppppmmppp = some tableRootppppmmppp := by decide +kernel

theorem signsRootppppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppp) : AllHold (SFact.Holds V) tableRootppppmmppp :=
  S.stage_signs hp (inputRootppppmmppp_sound S hp) signsRootppppmmppp_checked

def seedsRootppppmmppp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨17,true,(196401/1000000)⟩ 0,(196401/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨67,true,(123457/1000000)⟩ 1,(123457/1000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(143897/1000000)⟩ 2,(143897/1000000)),
   (.ancestor ⟨127,true,(4109/20000)⟩ 3,(4109/20000)),
   (.ancestor ⟨136,true,(14343/50000)⟩ 4,(14343/50000)),
   (.ancestor ⟨138,true,(10837/31250)⟩ 5,(10837/31250)),
   (.ancestor ⟨156,true,(26657/250000)⟩ 6,(26657/250000)),
   (.ancestor ⟨157,true,(106961/1000000)⟩ 7,(106961/1000000)),
   (.ancestor ⟨167,true,(5043/50000)⟩ 8,(5043/50000)),
   (.ancestor ⟨169,true,(50427/500000)⟩ 9,(50427/500000)),
   (.ancestor ⟨178,true,(125031/1000000)⟩ 10,(125031/1000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 11,(123477/1000000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨269,true,(133249/1000000)⟩ 12,(133249/1000000)),
   (.ancestor ⟨278,true,(26261/250000)⟩ 13,(26261/250000)),
   (.ancestor ⟨279,true,(69449/500000)⟩ 14,(69449/500000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 15,(18341/125000)),
   (.ancestor ⟨359,true,(244441/1000000)⟩ 16,(244441/1000000)),
   (.ancestor ⟨369,true,(297483/1000000)⟩ 17,(297483/1000000)),
   (.ancestor ⟨378,true,(128753/1000000)⟩ 18,(128753/1000000)),
   (.ancestor ⟨379,true,(111483/1000000)⟩ 19,(111483/1000000)),
   (.ancestor ⟨389,true,(83309/250000)⟩ 20,(83309/250000)),
   (.ancestor ⟨469,true,(38869/125000)⟩ 21,(38869/125000)),
   (.ancestor ⟨479,true,(15619/125000)⟩ 22,(15619/125000)),
   (.ancestor ⟨569,true,(130357/1000000)⟩ 23,(130357/1000000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨17,false,(147387/250000)⟩ 24,(147387/250000)),
   (.cap (0,3,9) true .box,(19078515359/20000000000)),
   (.ancestor ⟨69,false,(818967/1000000)⟩ 25,(818967/1000000)),
   (.ancestor ⟨79,false,(307019/500000)⟩ 26,(307019/500000)),
   (.ancestor ⟨127,false,(6347/12500)⟩ 27,(6347/12500)),
   (.ancestor ⟨134,false,(153/500)⟩ 28,(153/500)),
   (.ancestor ⟨136,false,(9912/15625)⟩ 29,(9912/15625)),
   (.ancestor ⟨137,false,(39531/100000)⟩ 30,(39531/100000)),
   (.cap (2,3,4) true .box,(120361209231/200000000000)),
   (.ancestor ⟨237,false,(58131/100000)⟩ 31,(58131/100000)),
   (.ancestor ⟨269,false,(466201/1000000)⟩ 32,(466201/1000000)),
   (.ancestor ⟨349,false,(7137/20000)⟩ 33,(7137/20000)),
   (.ancestor ⟨369,false,(126087/200000)⟩ 34,(126087/200000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000))]

def ancestorsRootppppmmppp : Array Endpoint := #[
   recordAt recordsRootppppmmpp 93,
   recordAt recordsRootppppmmpp 70,
   recordAt recordsRootppppmmpp 158,
   recordAt recordsRootppppmmpp 150,
   recordAt recordsRootppppmmpp 74,
   recordAt recordsRootppppmmpp 176,
   recordAt recordsRootppppmmpp 144,
   recordAt recordsRootppppmmpp 94,
   recordAt recordsRootppppmmpp 71,
   recordAt recordsRootppppmmpp 145,
   recordAt recordsRootppppmmpp 69,
   recordAt recordsGlobalFinal 132,
   recordAt recordsRootppppmmpp 164,
   recordAt recordsRootppppmmpp 135,
   recordAt recordsRootppppmmpp 160,
   recordAt recordsGlobalFinal 127,
   recordAt recordsRootppppmmpp 79,
   recordAt recordsRootppppmmpp 77,
   recordAt recordsRootppppmmpp 175,
   recordAt recordsRootppppmmpp 64,
   recordAt recordsRootppppmmpp 178,
   recordAt recordsRootppppmmpp 179,
   recordAt recordsRootppppmmpp 173,
   recordAt recordsRootppppmmpp 174,
   recordAt recordsRootppppmmpp 83,
   recordAt recordsRootppppmmpp 81,
   recordAt recordsRootppppmmpp 84,
   recordAt recordsRootppppmmpp 60,
   recordAt recordsRootppppmmpp 53,
   recordAt recordsRootppppmmpp 165,
   recordAt recordsRootppppmmpp 154,
   recordAt recordsRootppppmmpp 153,
   recordAt recordsRootppppmmpp 90,
   recordAt recordsRootppppmmpp 63,
   recordAt recordsRootppppmmpp 166]

theorem seedsRootppppmmppp_checked :
    (seedsRootppppmmppp.all (fun (b,v) => b.check inputRootppppmmppp tableRootppppmmppp ancestorsRootppppmmppp v)) = true := by decide +kernel

theorem ancestorsRootppppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppp) : RecordsHold A ancestorsRootppppmmppp := by
  intro i hi
  have h : i < 35 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 93
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 70
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 158
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 150
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 74
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 176
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 94
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 71
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 145
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 69
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppp) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 164
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 135
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 160
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppp) (by decide +kernel) hp)) 127
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 79
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 77
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 175
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 64
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 178
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 179
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 173
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 174
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 83
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 81
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 84
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 60
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 53
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 165
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 154
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 153
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 90
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 63
  · exact S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppp) (by decide +kernel) hp)) 166

def stepsRootppppmmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [15,1,7],⟨16,true,(73157/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [8,7,35],⟨69,true,(316357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [37,10,4,1,53,18,24],⟨569,true,(130651/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,2,8,false⟩) [40,54,8,7,5,23,27],⟨258,true,(99101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,2,5,true⟩) [51,36,31,30,20,55,22],⟨257,true,(3161/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [8,7,54],⟨69,true,(316651/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [37,10,4,1,57,18,24],⟨569,true,(130687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [8,7,58],⟨69,true,(316687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [37,10,4,1,59,18,24],⟨569,true,(130691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [8,7,60],⟨69,true,(316691/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [37,10,4,1,61,18,24],⟨569,true,(32673/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [8,7,62],⟨69,true,(79173/250000)⟩⟩]

def recordsRootppppmmppp : Array Endpoint := recordsThrough seedsRootppppmmppp stepsRootppppmmppp 12

theorem recordsRootppppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppp) : RecordsHold A recordsRootppppmmppp := by
  have hsigns := signsRootppppmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmppp_sound S hp) (ancestorsRootppppmmppp_sound S hp) seedsRootppppmmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmppp stepsRootppppmmppp 12) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmppp.drop 0).take 12) (by decide +kernel)
  exact h0

def factorsRootppppmmppp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,3,9),5,0,1,true⟩,39,28,8,6,0,0,3⟩,[((-93/1000),[0]),((19078515359/20000000000),[0,4]),((-93/1000),[0,12])]⟩,
   ⟨.endpoint (0,3,5) true 6,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,5,9) true 8,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,4,7) [6] true (.standard 0),(2,3,7),(2,3,4),(2,4,7),true,true,true,(2697/5000),21,46⟩,[((22219222624551/200000000000000),[]),((651/2500),[1]),((68281209231/200000000000),[1,2]),((-120361209231/200000000000),[1,9]),((-279/1000),[2,3]),((-12481209231/200000000000),[2,8]),((2697/5000),[3,9]),((-2697/5000),[8]),((12481209231/200000000000),[9])]⟩]

def polynomialsRootppppmmppp : List Polynomial := factorsRootppppmmppp.map PhysicalFactor.polynomial

theorem factorsRootppppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppp) : ∀ p ∈ polynomialsRootppppmmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmppp_sound S hp) (signsRootppppmmppp_sound S hp) (recordsRootppppmmppp_sound S hp)
  decide +kernel

def midRootppppmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(352921/500000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((107797/1000000),(617011/1000000)),((139983/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(88151/125000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmppp : List Cut := [
   ⟨1,5,true,(69537/500000)⟩,
   ⟨2,4,true,(107701/1000000)⟩,
   ⟨3,8,false,(88151/125000)⟩,
   ⟨0,4,true,(107797/1000000)⟩,
   ⟨1,5,true,(139983/1000000)⟩]

theorem midRootppppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppp) : midRootppppmmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppp) : boxRootppppmmppp.Holds x := by
  have hb := midRootppppmmppp_sound S hp
  have hf := factorsRootppppmmppp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((107797/1000000),(617011/1000000)),((139983/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(88151/125000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmppp.drop 0).take 5) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
