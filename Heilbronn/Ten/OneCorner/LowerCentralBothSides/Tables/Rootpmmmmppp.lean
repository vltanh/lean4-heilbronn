module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmmmpp

/-! Exact signed and affine deductions for rootpmmmmppp. -/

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

def pathRootpmmmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) false,Bracket.fact (1,7,8) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,4,7) true]

def inputRootpmmmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(29193/50000)),((94969/500000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((317131/1000000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(471189/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppp) : inputRootpmmmmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmmmppp) (by decide +kernel) hp))) (boxRootpmmmmpp_sound S (scope_sound (earlier := pathRootpmmmmpp) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmmmppp : List SignStep := [
   .box (0,6,9) true (10903188821/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (4381259439/125000000000),
   .box (3,5,9) false (1094213877/100000000000),
   .box (4,5,8) true (26339679877/500000000000),
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 2 8 true ⟨(0,6,7),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,7),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,7),[],0,Bracket.fact (7,3,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (166052185937/250000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) true),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true),
   .capacity ⟨(0,1,4),[5,7],6,Bracket.fact (4,0,6) true⟩ false (120890021/156250000) .box,
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true)]

def tableRootpmmmmppp : List SFact := conclusions (initial ++ pathRootpmmmmppp) traceRootpmmmmppp

theorem signsRootpmmmmppp_checked :
    replaySigns inputRootpmmmmppp (initial ++ pathRootpmmmmppp) traceRootpmmmmppp = some tableRootpmmmmppp := by decide +kernel

theorem signsRootpmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppp) : AllHold (SFact.Holds V) tableRootpmmmmppp :=
  S.stage_signs hp (inputRootpmmmmppp_sound S hp) signsRootpmmmmppp_checked

def seedsRootpmmmmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,4) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.floor (0,2,3) true,(9729381/62500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,6) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,7) false .box,(351651069/625000000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000))]

def ancestorsRootpmmmmppp : Array Endpoint := #[
   ]

theorem seedsRootpmmmmppp_checked :
    (seedsRootpmmmmppp.all (fun (b,v) => b.check inputRootpmmmmppp tableRootpmmmmppp ancestorsRootpmmmmppp v)) = true := by decide +kernel

def stepsRootpmmmmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [36,16,10],⟨15,false,(188321/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [9,3,2,10,36],⟨45,true,(32521/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 8)) [25,2,18,6,12,8,40],⟨126,true,(58357/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [32,11,22,23,19,24,44],⟨168,true,(103003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,28,5,48,1,25,42],⟨68,true,(20711/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,9))) [15,2,37],⟨49,true,(193151/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,6,9,1) [5,7] false)) [37],⟨69,true,(171651/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [2],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [33],⟨14,false,(12089/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,9,4],⟨147,false,(12553/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [47,4,17,52,35],⟨127,true,(103/800)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [24,52,11,7,38],⟨128,true,(130399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [49,13,32,52,51,56,41],⟨126,true,(69881/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [52,28,5,48,1,25,42],⟨68,true,(5897/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [11,32,24,19,56,29,43],⟨269,true,(1923/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [11,52,34],⟨23,true,(205071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [39,52,37],⟨129,false,(586137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,55,21],⟨129,true,(1259/4000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [23,59,29],⟨239,true,(5643/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [57,4,17,52,35],⟨127,true,(34319/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [58,62,32,52,51,56,41],⟨126,true,(15747/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [52,28,60,48,1,25,42],⟨68,true,(153209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,64,21],⟨129,true,(80819/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [65,4,17,52,35],⟨127,true,(71913/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [66,67,32,52,51,56,41],⟨126,true,(20079/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,68,21],⟨129,true,(164913/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [69,4,17,52,35],⟨127,true,(36249/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [66,70,32,52,51,56,41],⟨126,true,(161647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [70,52,37],⟨29,true,(77891/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,71,21],⟨129,true,(82749/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [72,4,17,52,35],⟨127,true,(145371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,8,9⟩)) [24,73,63,7,38],⟨289,true,(6801/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,6,8⟩)) [76,51,73,32,41],⟨269,true,(19277/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [66,74,32,52,51,56,41],⟨126,true,(40457/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [74,52,37],⟨29,true,(312149/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,75,21],⟨129,true,(331371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [23,77,29],⟨239,true,(56477/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [78,4,17,52,35],⟨127,true,(72719/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,8,9⟩)) [24,79,81,7,38],⟨289,true,(21797/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,6,8⟩)) [83,51,79,32,41],⟨269,true,(96553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [66,80,32,52,51,56,41],⟨126,true,(80943/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [80,52,37],⟨29,true,(624673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,82,21],⟨129,true,(165719/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [23,84,29],⟨239,true,(282553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [85,4,17,52,35],⟨127,true,(7273/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,8,9⟩)) [24,86,88,7,38],⟨289,true,(2181/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,6,8⟩)) [90,51,86,32,41],⟨269,true,(96611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [66,87,32,52,51,56,41],⟨126,true,(161897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [87,52,37],⟨29,true,(31237/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,89,21],⟨129,true,(16573/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [23,91,29],⟨239,true,(282611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [92,4,17,52,35],⟨127,true,(18183/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,8,9⟩)) [24,93,95,7,38],⟨289,true,(21813/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,6,8⟩)) [97,51,93,32,41],⟨269,true,(96623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [66,94,32,52,51,56,41],⟨126,true,(1619/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [94,52,37],⟨29,true,(312381/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,96,21],⟨129,true,(41433/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [23,98,29],⟨239,true,(282623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [99,4,17,52,35],⟨127,true,(29093/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,8,9⟩)) [24,100,102,7,38],⟨289,true,(109069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,6,8⟩)) [104,51,100,32,41],⟨269,true,(48313/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 6 8 9)) [66,101,32,52,51,56,41],⟨126,true,(161901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,7))) [103,52,36],⟨27,true,(276823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [101,52,37],⟨29,true,(312383/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [101,39,52],⟨19,true,(5841/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [26,103,21],⟨129,true,(66293/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [23,105,29],⟨239,true,(141313/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [106,109,19,52,61],⟨16,true,(370677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,8,9⟩)) [24,108,111,7,38],⟨289,true,(10907/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,6,8⟩)) [113,51,108,32,41],⟨269,true,(96627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [110,52,37],⟨29,true,(624767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [110,39,52],⟨19,true,(73013/500000)⟩⟩]

def recordsRootpmmmmppp : Array Endpoint := recordsThrough seedsRootpmmmmppp stepsRootpmmmmppp 72

theorem recordsRootpmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppp) : RecordsHold A recordsRootpmmmmppp := by
  have hsigns := signsRootpmmmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmmmppp_sound S hp) records_empty seedsRootpmmmmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmmmppp stepsRootpmmmmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmmmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmmmppp stepsRootpmmmmppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmmmppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmmmppp stepsRootpmmmmppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmmmppp.drop 48).take 24) (by decide +kernel)
  exact h2

def factorsRootpmmmmppp : List PhysicalFactor := [
   ⟨.endpoint (1,4,7) false 54,[((12553/31250),[]),((-1),[0,3]),(1,[0,8]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,1,5) false 45,[((188321/500000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 24,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 23,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 26,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,8) false 25,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 114,[((-96627/1000000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 27,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (4,7,9) false 30,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,7) true 103,[((-29093/200000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,9) true 110,[((-66293/200000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,6) true 106,[((-161901/1000000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,4,7) false 14,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 15,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 20,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 21,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 17,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 48,[((-103003/1000000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (1,6,9) true 19,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,7) true 107,[((-276823/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 115,[((-624767/1000000),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,4,7) true 9,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,9) true 50,[((-193151/500000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,4,5) true 46,[((-32521/250000),[]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (0,1,2) false 52,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,4) false 2,[((-347/500),[]),(1,[0,3])]⟩,
   ⟨.endpoint (0,1,7) false 4,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 116,[((-73013/500000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 112,[((-370677/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 10,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (6,7,8) true 31,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,8,9) false 32,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (2,3,4,7) [6] false) true,[((551/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,3]),(1,[3,9]),((-1),[8])]⟩]

def polynomialsRootpmmmmppp : List Polynomial := factorsRootpmmmmppp.map PhysicalFactor.polynomial

theorem factorsRootpmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppp) : ∀ p ∈ polynomialsRootpmmmmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmmmppp_sound S hp) (signsRootpmmmmppp_sound S hp) (recordsRootpmmmmppp_sound S hp)
  decide +kernel

def midRootpmmmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(29193/50000)),((94969/500000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((317131/1000000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(471189/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmmmppp : Box := [((82157/100000),(830229/1000000)),((82157/100000),(211181/250000)),((20219/31250),(836599/1000000)),((82157/100000),(211181/250000)),((112017/1000000),(307007/1000000)),((344123/1000000),(573149/1000000)),((797157/1000000),(819153/1000000)),((5407/12500),(461433/1000000)),((66057/200000),(28909/62500)),((26919/40000),(824743/1000000)),((19173/20000),(99567/100000)),((22019/200000),(14549/100000)),((9279/31250),(40439/125000)),((62149/62500),1)]

def cutsRootpmmmmppp : List Cut := [
   ⟨22,1,true,(624767/1000000)⟩,
   ⟨26,0,true,(789139/1000000)⟩,
   ⟨26,1,true,(788851/1000000)⟩,
   ⟨24,3,true,(123003/250000)⟩,
   ⟨27,3,true,(788851/1000000)⟩,
   ⟨29,12,true,(165983/1000000)⟩,
   ⟨3,2,true,(136549/250000)⟩,
   ⟨3,10,true,(459971/500000)⟩,
   ⟨3,11,false,(27457/62500)⟩,
   ⟨11,12,true,(46261/250000)⟩,
   ⟨14,0,false,(866071/1000000)⟩,
   ⟨14,12,false,(54799/125000)⟩,
   ⟨14,13,true,(187851/200000)⟩,
   ⟨30,4,true,(107381/1000000)⟩,
   ⟨1,4,false,(477283/1000000)⟩,
   ⟨19,7,false,(565071/1000000)⟩,
   ⟨31,6,true,(213999/500000)⟩,
   ⟨12,6,true,(429147/1000000)⟩,
   ⟨4,6,false,(170233/200000)⟩,
   ⟨20,9,true,(78693/250000)⟩,
   ⟨28,8,true,(10067/31250)⟩,
   ⟨10,9,true,(166883/500000)⟩,
   ⟨13,9,false,(857717/1000000)⟩,
   ⟨0,9,true,(366031/1000000)⟩,
   ⟨7,6,true,(528467/1000000)⟩,
   ⟨5,8,false,(625003/1000000)⟩,
   ⟨32,5,true,(105843/500000)⟩,
   ⟨15,9,true,(425941/1000000)⟩,
   ⟨33,7,true,(149079/500000)⟩,
   ⟨33,11,false,(432291/1000000)⟩,
   ⟨23,9,true,(236027/500000)⟩,
   ⟨18,11,false,(13311/31250)⟩,
   ⟨34,6,true,(626537/1000000)⟩,
   ⟨34,7,true,(155151/500000)⟩,
   ⟨34,11,false,(386823/1000000)⟩,
   ⟨25,4,false,(198789/500000)⟩,
   ⟨25,5,true,(135009/500000)⟩,
   ⟨36,2,false,(866071/1000000)⟩,
   ⟨35,1,false,(866071/1000000)⟩,
   ⟨37,11,false,(54449/200000)⟩,
   ⟨39,8,false,(290713/500000)⟩,
   ⟨2,3,false,(866071/1000000)⟩,
   ⟨21,11,true,(107381/1000000)⟩,
   ⟨26,0,true,(801319/1000000)⟩,
   ⟨26,1,true,(801319/1000000)⟩,
   ⟨27,3,true,(801319/1000000)⟩,
   ⟨3,2,true,(143867/250000)⟩,
   ⟨3,10,true,(466667/500000)⟩,
   ⟨11,12,true,(198913/1000000)⟩,
   ⟨14,0,false,(860603/1000000)⟩,
   ⟨14,12,false,(12437/31250)⟩,
   ⟨14,13,true,(238583/250000)⟩,
   ⟨30,4,true,(108063/1000000)⟩,
   ⟨19,7,false,(131301/250000)⟩,
   ⟨19,12,true,(1119/5000)⟩,
   ⟨4,6,false,(839907/1000000)⟩,
   ⟨9,9,false,(427601/500000)⟩,
   ⟨28,8,true,(324191/1000000)⟩,
   ⟨13,9,false,(211701/250000)⟩,
   ⟨5,8,false,(552109/1000000)⟩,
   ⟨15,9,true,(245233/500000)⟩,
   ⟨33,7,true,(318809/1000000)⟩,
   ⟨17,9,true,(262281/500000)⟩,
   ⟨34,6,true,(173277/250000)⟩,
   ⟨34,7,true,(174987/500000)⟩,
   ⟨25,4,false,(389557/1000000)⟩,
   ⟨25,5,true,(274973/1000000)⟩,
   ⟨36,2,false,(860603/1000000)⟩,
   ⟨35,1,false,(860603/1000000)⟩,
   ⟨37,11,false,(267779/1000000)⟩,
   ⟨2,3,false,(860603/1000000)⟩,
   ⟨21,11,true,(108063/1000000)⟩,
   ⟨26,0,true,(806411/1000000)⟩,
   ⟨26,1,true,(806411/1000000)⟩,
   ⟨27,3,true,(806411/1000000)⟩,
   ⟨3,2,true,(294231/500000)⟩,
   ⟨3,10,true,(938783/1000000)⟩,
   ⟨14,0,false,(426979/500000)⟩,
   ⟨14,12,false,(95051/250000)⟩,
   ⟨14,13,true,(964817/1000000)⟩,
   ⟨30,4,true,(13613/125000)⟩,
   ⟨19,7,false,(125063/250000)⟩,
   ⟨19,12,true,(10201/40000)⟩,
   ⟨4,6,false,(833569/1000000)⟩,
   ⟨9,9,false,(211607/250000)⟩,
   ⟨28,8,true,(326713/1000000)⟩,
   ⟨13,9,false,(419793/500000)⟩,
   ⟨5,8,false,(128901/250000)⟩,
   ⟨32,5,true,(291167/1000000)⟩,
   ⟨17,9,true,(120209/200000)⟩,
   ⟨34,6,true,(367167/500000)⟩,
   ⟨34,7,true,(375909/1000000)⟩,
   ⟨34,11,false,(127509/500000)⟩,
   ⟨25,4,false,(96569/250000)⟩,
   ⟨36,2,false,(426979/500000)⟩,
   ⟨35,1,false,(426979/500000)⟩,
   ⟨2,3,false,(426979/500000)⟩,
   ⟨21,11,true,(13613/125000)⟩,
   ⟨26,0,true,(406343/500000)⟩,
   ⟨26,1,true,(406343/500000)⟩,
   ⟨27,3,true,(406343/500000)⟩,
   ⟨3,2,true,(151349/250000)⟩,
   ⟨3,10,true,(472739/500000)⟩,
   ⟨8,2,false,(853303/1000000)⟩,
   ⟨14,0,false,(211181/250000)⟩,
   ⟨14,12,false,(178733/500000)⟩,
   ⟨14,13,true,(977529/1000000)⟩,
   ⟨30,4,true,(22019/200000)⟩,
   ⟨6,6,false,(819153/1000000)⟩,
   ⟨6,7,true,(19491/50000)⟩,
   ⟨6,10,true,(19173/20000)⟩,
   ⟨19,7,false,(461433/1000000)⟩,
   ⟨19,12,true,(9279/31250)⟩,
   ⟨9,9,false,(208261/250000)⟩,
   ⟨16,9,false,(824743/1000000)⟩,
   ⟨28,8,true,(66057/200000)⟩,
   ⟨5,8,false,(28909/62500)⟩,
   ⟨32,4,false,(307007/1000000)⟩,
   ⟨32,5,true,(344123/1000000)⟩,
   ⟨33,11,false,(723/3125)⟩,
   ⟨17,9,true,(26919/40000)⟩,
   ⟨34,6,true,(797157/1000000)⟩,
   ⟨34,7,true,(5407/12500)⟩,
   ⟨34,10,false,(99567/100000)⟩,
   ⟨34,11,false,(14549/100000)⟩,
   ⟨34,12,false,(87781/250000)⟩,
   ⟨36,2,false,(211181/250000)⟩,
   ⟨35,1,false,(211181/250000)⟩,
   ⟨38,5,false,(573149/1000000)⟩,
   ⟨2,3,false,(211181/250000)⟩,
   ⟨21,11,true,(22019/200000)⟩,
   ⟨26,0,true,(82157/100000)⟩,
   ⟨26,1,true,(82157/100000)⟩,
   ⟨27,3,true,(82157/100000)⟩,
   ⟨3,2,true,(20219/31250)⟩,
   ⟨8,2,false,(836599/1000000)⟩,
   ⟨14,0,false,(830229/1000000)⟩,
   ⟨14,12,false,(40439/125000)⟩,
   ⟨14,13,true,(62149/62500)⟩,
   ⟨30,4,true,(112017/1000000)⟩]

theorem midRootpmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppp) : midRootpmmmmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmmmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmmmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmppp) : boxRootpmmmmppp.Holds x := by
  have hb := midRootpmmmmppp_sound S hp
  have hf := factorsRootpmmmmppp_sound S hp
  have b0 : Box.Holds [((789139/1000000),(866071/1000000)),((788851/1000000),(879439/1000000)),((136549/250000),(879759/1000000)),((788851/1000000),(10993/12500)),((107381/1000000),(477283/1000000)),((105843/500000),(599997/1000000)),((528467/1000000),(170233/200000)),((149079/500000),(565071/1000000)),((10067/31250),(625003/1000000)),((236027/500000),(857717/1000000)),((459971/500000),1),((105749/1000000),(13311/31250)),((46261/250000),(54799/125000)),((187851/200000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmmmppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((801319/1000000),(860603/1000000)),((801319/1000000),(866071/1000000)),((143867/250000),(866071/1000000)),((801319/1000000),(866071/1000000)),((108063/1000000),(198789/500000)),((135009/500000),(599997/1000000)),((173277/250000),(839907/1000000)),((318809/1000000),(131301/250000)),((324191/1000000),(552109/1000000)),((262281/500000),(211701/250000)),((466667/500000),1),((107381/1000000),(54449/200000)),((1119/5000),(12437/31250)),((238583/250000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmmmppp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((806411/1000000),(426979/500000)),((806411/1000000),(426979/500000)),((294231/500000),(426979/500000)),((806411/1000000),(860603/1000000)),((13613/125000),(96569/250000)),((291167/1000000),(599997/1000000)),((367167/500000),(833569/1000000)),((375909/1000000),(125063/250000)),((326713/1000000),(128901/250000)),((120209/200000),(419793/500000)),((938783/1000000),1),((108063/1000000),(127509/500000)),((10201/40000),(95051/250000)),((964817/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmmmppp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((406343/500000),(211181/250000)),((406343/500000),(211181/250000)),((151349/250000),(211181/250000)),((406343/500000),(426979/500000)),((22019/200000),(307007/1000000)),((344123/1000000),(599997/1000000)),((797157/1000000),(819153/1000000)),((5407/12500),(461433/1000000)),((66057/200000),(28909/62500)),((26919/40000),(824743/1000000)),((19173/20000),(99567/100000)),((13613/125000),(14549/100000)),((9279/31250),(87781/250000)),((977529/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmmmppp.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((82157/100000),(830229/1000000)),((82157/100000),(211181/250000)),((20219/31250),(836599/1000000)),((82157/100000),(211181/250000)),((112017/1000000),(307007/1000000)),((344123/1000000),(573149/1000000)),((797157/1000000),(819153/1000000)),((5407/12500),(461433/1000000)),((66057/200000),(28909/62500)),((26919/40000),(824743/1000000)),((19173/20000),(99567/100000)),((22019/200000),(14549/100000)),((9279/31250),(40439/125000)),((62149/62500),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpmmmmppp.drop 128).take 12) (by decide +kernel)
  exact b4

theorem terminalRootpmmmmppp_checked : emptyBox polynomialsRootpmmmmppp[6]! boxRootpmmmmppp = true := by decide +kernel

theorem caseRootpmmmmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmmmppp) : False :=
  by
  apply emptyBox_sound terminalRootpmmmmppp_checked (boxRootpmmmmppp_sound S hp)
  apply factorsRootpmmmmppp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmmmppp) (n := 6) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
