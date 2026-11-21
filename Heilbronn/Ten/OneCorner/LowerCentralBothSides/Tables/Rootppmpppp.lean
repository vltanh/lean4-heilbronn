module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmppp

/-! Exact signed and affine deductions for rootppmpppp. -/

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

def pathRootppmpppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) true]

def inputRootppmpppp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((14937/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((3022/15625),(668101/1000000)),((515021/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppp) : inputRootppmpppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppp) (by decide +kernel) hp))) (boxRootppmppp_sound S (scope_sound (earlier := pathRootppmppp) (later := pathRootppmpppp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppp : List SignStep := [
   .box (0,3,7) true (72746867659/1000000000000),
   .box (0,7,8) false (21511450313/500000000000),
   .box (1,4,5) false (-733380253/100000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,7,8),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,0,4) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,0,4) false)]

def tableRootppmpppp : List SFact := conclusions (initial ++ pathRootppmpppp) traceRootppmpppp

theorem signsRootppmpppp_checked :
    replaySigns inputRootppmpppp (initial ++ pathRootppmpppp) traceRootppmpppp = some tableRootppmpppp := by decide +kernel

theorem signsRootppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppp) : AllHold (SFact.Holds V) tableRootppmpppp :=
  S.stage_signs hp (inputRootppmpppp_sound S hp) signsRootppmpppp_checked

def seedsRootppmpppp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.floor (0,1,8) false,(188168621329/500000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(4293903/25000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(19291952127/50000000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,3,9) true [7],(279/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,5,9) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,5) true [6],(279/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [6],(279/1000)),
   (.cost (3,5,9) false [6,7],(347/500)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,3,4) true .box,(20706097/25000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,3,5) false .box,(77401085063/100000000000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,4,6) false .box,(3736109897/6250000000)),
   (.cap (2,3,4) true .box,(53829/100000)),
   (.cap (2,3,8) false .box,(4166418429/10000000000)),
   (.cap (2,3,9) true .box,(212871051/250000000)),
   (.cap (2,8,9) true .box,(47296437/62500000)),
   (.cap (3,5,9) false .box,(79447000473/100000000000)),
   (.cap (4,5,9) false .box,(69190882623/100000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppmpppp : Array Endpoint := #[
   ]

theorem seedsRootppmpppp_checked :
    (seedsRootppmpppp.all (fun (b,v) => b.check inputRootppmpppp tableRootppmpppp ancestorsRootppmpppp v)) = true := by decide +kernel

def stepsRootppmpppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [19,10,1],⟨14,true,(144079/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,9) 7)) [50,16,21],⟨379,false,(178471/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [55,28,41],⟨278,false,(570743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [57,39,40],⟨457,false,(505909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [16,59,19,0,48],⟨17,true,(124631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,8,9⟩)) [23,26,24,25,55],⟨235,true,(48359/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [24,0,17,4,45],⟨123,true,(431459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,9⟩)) [36,15,34,17,49],⟨369,true,(116909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,8,9⟩)) [23,33,24,32,52],⟨389,true,(135969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [24,34,64,66,56],⟨236,true,(95471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [24,3,17,8,45],⟨129,true,(179239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [24,41,28,67,55],⟨379,true,(101999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 6)) [9,15,37,0,11,14,49],⟨46,true,(54081/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [19,10,63],⟨14,true,(310631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,9))) [70,16,21],⟨139,true,(287999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [54,28,70],⟨237,false,(328243/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [14],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [65],⟨134,false,(568541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [16,72,19,0,76],⟨17,true,(137213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [24,13,64,69,75],⟨259,true,(113561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,8,9⟩)) [23,78,24,25,55],⟨235,true,(19849/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [24,0,73,4,45],⟨123,true,(108267/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [23,14,32,80,52],⟨138,true,(123023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [24,15,68,73,75],⟨369,true,(31913/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [24,34,79,82,56],⟨236,true,(19437/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [24,3,73,8,45],⟨129,true,(182853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 1 8 9)) [2,24,22,4,3,23,75],⟨89,true,(440703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 3 9)) [0,40,73,12,3,35,45],⟨157,true,(106023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [19,10,77],⟨14,true,(323213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [38,19,86],⟨145,true,(292023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [80],⟨134,false,(141733/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [89,16,19],⟨347,false,(95233/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [16,87,19,0,89],⟨17,true,(69833/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [24,13,79,84,75],⟨259,true,(57343/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,8,9⟩)) [23,92,24,25,55],⟨235,true,(99383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [24,15,83,73,75],⟨369,true,(128337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [24,34,93,94,56],⟨236,true,(97293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,9⟩)) [24,35,93,70,56],⟨237,true,(64119/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 9)) [0,27,73,6,3,95,45],⟨126,true,(144193/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [19,10,91],⟨14,true,(162833/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [16,98,19,0,89],⟨17,true,(140069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [24,13,93,84,75],⟨259,true,(114721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,8,9⟩)) [23,100,24,25,55],⟨235,true,(99387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [96,0,16,4,75],⟨37,true,(3282/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [19,10,99],⟨14,true,(326069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [16,103,19,0,89],⟨17,true,(28027/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [24,13,101,84,75],⟨259,true,(57361/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [19,10,104],⟨14,true,(65227/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [16,106,19,0,89],⟨17,true,(70073/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [19,10,107],⟨14,true,(163073/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [108],⟨12,true,(163073/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [16,108,19,0,89],⟨17,true,(35037/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [109,70,4,21,0,28,75],⟨79,true,(5457/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [19,10,110],⟨14,true,(81537/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [39,10,111],⟨49,true,(12897/40000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [112],⟨12,true,(81537/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,6⟩)) [97,112,18,114,47],⟨16,true,(9809/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 7 8 9)) [41,0,85,16,111,81,50],⟨78,true,(63/320)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 4)) [0,37,14,11,112,34,44],⟨156,true,(127259/1000000)⟩⟩]

def recordsRootppmpppp : Array Endpoint := recordsThrough seedsRootppmpppp stepsRootppmpppp 59

theorem recordsRootppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppp) : RecordsHold A recordsRootppmpppp := by
  have hsigns := signsRootppmpppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppp_sound S hp) records_empty seedsRootppmpppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppp stepsRootppmpppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppp stepsRootppmpppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpppp stepsRootppmpppp 59) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpppp.drop 48).take 11) (by decide +kernel)
  exact h2

def factorsRootppmpppp : List PhysicalFactor := [
   ⟨.quadArea (4,9,1,0) true (.original (.scalar 46)) [7] 20 113 112 3,[((-1199421/40000000),[]),((-32473/100000),[0,3]),((77373/100000),[0,12]),((32473/100000),[3,13]),((-32473/100000),[12])]⟩,
   ⟨.quadArea (2,3,9,1) true (.original (.scalar 75)) [6,7] 24 80 84 73,[((-52661481147/1000000000000),[]),((-876853/1000000),[0]),((876853/1000000),[0,12]),((-155853/1000000),[1,2]),((155853/1000000),[1,13]),((-721/1000),[2,12]),((721/1000),[13])]⟩,
   ⟨.quadArea (4,1,6,3) true (.original (.contact 2)) [7] 18 14 30 15,[((-8649/1000000),[]),((449/1000),[0]),((-1),[0,2,3]),(1,[0,2,6]),((551/1000),[0,3]),((-1),[0,6]),(1,[2,3,7]),((-551/1000),[2,6]),((-551/1000),[3,7]),((551/1000),[6]),((-449/1000),[7])]⟩,
   ⟨.quadArea (4,1,5,6) true (.original (.scalar 51)) [7] 88 18 37 117,[((-11835087/1000000000),[]),((929859897/6250000000),[0,3]),((-3736109897/6250000000),[0,4]),((449/1000),[0,6]),((-929859897/6250000000),[3,5]),((929859897/6250000000),[4]),((449/1000),[4,7]),((-449/1000),[5,6])]⟩,
   ⟨.quadArea (3,9,5,2) false (.original (.scalar 56)) [6,7] 36 24 101 105,[((-5700937707/500000000000),[]),((79447000473/100000000000),[1,2]),((-404361/500000),[1,5]),((1425199527/100000000000),[1,13]),((-404361/500000),[2,4]),((1425199527/100000000000),[2,12]),((404361/500000),[5]),((-1425199527/100000000000),[13])]⟩,
   ⟨.endpoint (2,3,7) true 74,[((328243/500000),[]),((-1),[1,2]),(1,[1,9]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (2,7,8) false 61,[((570743/1000000),[]),(1,[1,9]),((-1),[1,11]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (3,7,9) false 60,[((178471/500000),[]),((-1),[2,8]),(1,[2,12]),(1,[8,13]),(1,[9]),((-1),[9,12]),((-1),[13])]⟩,
   ⟨.endpoint (4,5,7) false 62,[((505909/1000000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (1,3,4) true 89,[((-108267/250000),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 23,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 24,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,7,9) true 28,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 27,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 32,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,9) false 36,[((-347/500),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (4,7,9) false 39,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,6) true 37,[((-93/1000),[]),(1,[3,5]),((-1),[3,7]),((-1),[4]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.endpoint (1,2,5) false 13,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 16,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,9) true 73,[((-287999/1000000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) false 15,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,7) false 19,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,6) false 18,[((-279/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 6,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,7) true 102,[((-3282/15625),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,4,7) true 10,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,6) false 71,[((-54081/500000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,7,8) false 116,[((-63/320),[]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (0,7,9) true 111,[((-5457/40000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,6) true 11,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (7,8,9) true 41,[((-93/1000),[]),(1,[8,11]),((-1),[8,13]),((-1),[9,10]),(1,[9,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (5,7,9) true 40,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (8,3,4,0,2) true false (.original (.scalar 53)),[((1023/1000),[1,2]),((-6063581571/10000000000),[1,11])]⟩,
   ⟨.pentagon (2,8,3,1,0) true true (.original (.scalar 42)),[((-1023/1000),[0,1]),((1023/1000),[0,10]),((9671190683/12500000000),[1,11])]⟩,
   ⟨.pentagon (4,9,0,2,8) true false (.original (.scalar 58)),[((31128003121/100000000000),[1]),((71171996879/100000000000),[1,11]),((-1023/1000),[1,13]),((31128003121/100000000000),[3,11]),((-31128003121/100000000000),[10]),((1023/1000),[10,13]),((-1023/1000),[11,12])]⟩,
   ⟨.relation (.quad (0,4,9,1) [7] false) true,[((-449/1000),[]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,2,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1,2]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,6,3,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[2,6]),((-1),[2,12]),((-1),[7]),(1,[13])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.quadSupport (0,6,4,1) true (.original (.scalar 43)) [7] (.opposite [7] [7] 12),[((279/250),[0,3]),((-279/250),[0,6]),((-1885534623/2500000000),[3,7]),((1885534623/2500000000),[6])]⟩,
   ⟨.quadSupport (4,1,6,3) true (.original (.contact 2)) [7] (.standard 0),[((2697/5000),[0]),((-1),[0,2,3]),(1,[0,2,6]),((2303/5000),[0,3]),((-1),[0,6]),(1,[2,3,7]),((-2303/5000),[2,6]),((-2303/5000),[3,7]),((2303/5000),[6]),((-2697/5000),[7])]⟩,
   ⟨.quadSupport (4,7,5,3) true (.original (.scalar 90)) [6] (.opposite [6] [6] 12),[((279/250),[2,4]),((-279/250),[2,8]),((183767/250000),[3,5]),((-183767/250000),[3,9]),((-183767/250000),[4]),((-95233/250000),[4,9]),((-279/250),[5]),((95233/250000),[5,8]),((183767/250000),[8]),((279/250),[9])]⟩]

def polynomialsRootppmpppp : List Polynomial := factorsRootppmpppp.map PhysicalFactor.polynomial

theorem factorsRootppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppp) : ∀ p ∈ polynomialsRootppmpppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpppp_sound S hp) (signsRootppmpppp_sound S hp) (recordsRootppmpppp_sound S hp)
  decide +kernel

def midRootppmpppp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((14937/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((3022/15625),(668101/1000000)),((515021/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmpppp : Box := [((528203/1000000),(787867/1000000)),((238229/500000),(787867/1000000)),((94329/200000),(787867/1000000)),((29623/62500),(787867/1000000)),((39571/200000),(130021/250000)),((58851/500000),(12147/62500)),((367631/1000000),(171459/200000)),((88277/250000),(342301/500000)),((120053/500000),(587847/1000000)),((117561/200000),(172339/200000)),((356243/500000),1),((58851/500000),(61329/100000)),((58851/500000),(4733/20000)),((915691/1000000),1)]

def cutsRootppmpppp : List Cut := [
   ⟨13,2,true,(437387/1000000)⟩,
   ⟨13,12,false,(284719/1000000)⟩,
   ⟨22,0,false,(12833/15625)⟩,
   ⟨20,5,false,(288033/500000)⟩,
   ⟨21,9,true,(35033/62500)⟩,
   ⟨35,4,true,(154401/1000000)⟩,
   ⟨30,8,false,(332807/500000)⟩,
   ⟨17,5,false,(217419/1000000)⟩,
   ⟨17,13,true,(8819/10000)⟩,
   ⟨34,8,true,(97839/500000)⟩,
   ⟨37,8,true,(54297/250000)⟩,
   ⟨23,7,false,(778419/1000000)⟩,
   ⟨19,6,true,(312439/1000000)⟩,
   ⟨40,2,false,(12833/15625)⟩,
   ⟨39,1,false,(12833/15625)⟩,
   ⟨44,3,true,(467889/1000000)⟩,
   ⟨46,7,false,(384343/500000)⟩,
   ⟨50,7,false,(766977/1000000)⟩,
   ⟨2,7,false,(149541/200000)⟩,
   ⟨11,1,true,(467889/1000000)⟩,
   ⟨11,3,false,(12833/15625)⟩,
   ⟨26,11,true,(113233/1000000)⟩,
   ⟨32,12,true,(113233/1000000)⟩,
   ⟨13,2,true,(456467/1000000)⟩,
   ⟨13,12,false,(270779/1000000)⟩,
   ⟨22,0,false,(100861/125000)⟩,
   ⟨27,5,true,(113233/1000000)⟩,
   ⟨20,4,false,(295399/500000)⟩,
   ⟨28,7,true,(3397/10000)⟩,
   ⟨14,8,true,(56611/250000)⟩,
   ⟨21,9,true,(286727/500000)⟩,
   ⟨35,4,true,(10731/62500)⟩,
   ⟨30,8,false,(38467/62500)⟩,
   ⟨17,5,false,(102801/500000)⟩,
   ⟨17,13,true,(112639/125000)⟩,
   ⟨37,8,true,(113583/500000)⟩,
   ⟨23,7,false,(363127/500000)⟩,
   ⟨19,6,true,(84691/250000)⟩,
   ⟨40,2,false,(100861/125000)⟩,
   ⟨39,1,false,(100861/125000)⟩,
   ⟨44,3,true,(235433/500000)⟩,
   ⟨46,7,false,(144019/200000)⟩,
   ⟨11,1,true,(235433/500000)⟩,
   ⟨11,3,false,(100861/125000)⟩,
   ⟨26,11,true,(115257/1000000)⟩,
   ⟨32,12,true,(115257/1000000)⟩,
   ⟨13,2,true,(92723/200000)⟩,
   ⟨13,12,false,(266543/1000000)⟩,
   ⟨22,0,false,(802267/1000000)⟩,
   ⟨27,5,true,(115257/1000000)⟩,
   ⟨20,4,false,(287523/500000)⟩,
   ⟨28,7,true,(86443/250000)⟩,
   ⟨14,8,true,(29207/125000)⟩,
   ⟨21,9,true,(11629/20000)⟩,
   ⟨35,4,true,(183371/1000000)⟩,
   ⟨30,8,false,(60303/100000)⟩,
   ⟨17,4,false,(28747/50000)⟩,
   ⟨17,5,false,(8029/40000)⟩,
   ⟨17,12,false,(265203/1000000)⟩,
   ⟨17,13,true,(226851/250000)⟩,
   ⟨23,7,false,(713229/1000000)⟩,
   ⟨19,6,true,(351899/1000000)⟩,
   ⟨40,2,false,(802267/1000000)⟩,
   ⟨39,1,false,(802267/1000000)⟩,
   ⟨44,3,true,(47179/100000)⟩,
   ⟨46,7,false,(705083/1000000)⟩,
   ⟨11,1,true,(47179/100000)⟩,
   ⟨11,3,false,(802267/1000000)⟩,
   ⟨26,11,true,(115921/1000000)⟩,
   ⟨32,12,true,(115921/1000000)⟩,
   ⟨13,2,true,(465873/1000000)⟩,
   ⟨13,12,false,(265139/1000000)⟩,
   ⟨22,0,false,(160161/200000)⟩,
   ⟨27,5,true,(115921/1000000)⟩,
   ⟨20,4,false,(285001/500000)⟩,
   ⟨28,7,true,(86941/250000)⟩,
   ⟨14,8,true,(117989/500000)⟩,
   ⟨21,9,true,(9119/15625)⟩,
   ⟨35,4,true,(94877/500000)⟩,
   ⟨30,8,false,(149761/250000)⟩,
   ⟨17,4,false,(558921/1000000)⟩,
   ⟨17,5,false,(198489/1000000)⟩,
   ⟨17,12,false,(253539/1000000)⟩,
   ⟨17,13,true,(227477/250000)⟩,
   ⟨19,6,true,(358311/1000000)⟩,
   ⟨40,2,false,(160161/200000)⟩,
   ⟨39,1,false,(160161/200000)⟩,
   ⟨44,3,true,(47209/100000)⟩,
   ⟨46,7,false,(43731/62500)⟩,
   ⟨11,1,true,(47209/100000)⟩,
   ⟨11,3,false,(160161/200000)⟩,
   ⟨26,11,true,(116133/1000000)⟩,
   ⟨32,12,true,(116133/1000000)⟩,
   ⟨13,2,true,(466601/1000000)⟩,
   ⟨22,0,false,(795353/1000000)⟩,
   ⟨27,5,true,(116133/1000000)⟩,
   ⟨28,7,true,(348399/1000000)⟩,
   ⟨14,8,true,(59211/250000)⟩,
   ⟨21,9,true,(5843/10000)⟩,
   ⟨35,4,true,(96193/500000)⟩,
   ⟨30,8,false,(597783/1000000)⟩,
   ⟨17,4,false,(277/500)⟩,
   ⟨17,5,false,(19763/100000)⟩,
   ⟨17,12,false,(248949/1000000)⟩,
   ⟨17,13,true,(910809/1000000)⟩,
   ⟨19,6,true,(7217/20000)⟩,
   ⟨40,2,false,(795353/1000000)⟩,
   ⟨39,1,false,(795353/1000000)⟩,
   ⟨44,3,true,(236383/500000)⟩,
   ⟨46,7,false,(695637/1000000)⟩,
   ⟨11,1,true,(236383/500000)⟩,
   ⟨11,3,false,(795353/1000000)⟩,
   ⟨26,11,true,(116929/1000000)⟩,
   ⟨32,12,true,(116929/1000000)⟩,
   ⟨13,2,true,(234329/500000)⟩,
   ⟨22,0,false,(396331/500000)⟩,
   ⟨27,5,true,(116929/1000000)⟩,
   ⟨28,7,true,(350787/1000000)⟩,
   ⟨14,8,true,(118933/500000)⟩,
   ⟨21,9,true,(73201/125000)⟩,
   ⟨35,4,true,(38869/200000)⟩,
   ⟨30,8,false,(14827/25000)⟩,
   ⟨17,4,false,(268129/500000)⟩,
   ⟨17,5,false,(98083/500000)⟩,
   ⟨17,12,false,(243959/1000000)⟩,
   ⟨17,13,true,(913149/1000000)⟩,
   ⟨19,6,true,(90899/250000)⟩,
   ⟨40,2,false,(396331/500000)⟩,
   ⟨39,1,false,(396331/500000)⟩,
   ⟨44,3,true,(473243/1000000)⟩,
   ⟨46,7,false,(690891/1000000)⟩,
   ⟨11,1,true,(473243/1000000)⟩,
   ⟨11,3,false,(396331/500000)⟩,
   ⟨26,11,true,(58663/500000)⟩,
   ⟨32,12,true,(58663/500000)⟩,
   ⟨13,2,true,(469893/1000000)⟩,
   ⟨22,0,false,(6321/8000)⟩,
   ⟨27,1,true,(59261/125000)⟩,
   ⟨27,5,true,(58663/500000)⟩,
   ⟨28,7,true,(175989/500000)⟩,
   ⟨18,9,false,(862291/1000000)⟩,
   ⟨14,8,true,(239041/1000000)⟩,
   ⟨21,9,true,(29331/50000)⟩,
   ⟨35,4,true,(98177/500000)⟩,
   ⟨30,8,false,(295253/500000)⟩,
   ⟨17,4,false,(65979/125000)⟩,
   ⟨17,5,false,(19519/100000)⟩,
   ⟨17,12,false,(239913/1000000)⟩,
   ⟨17,13,true,(914479/1000000)⟩,
   ⟨19,6,true,(7317/20000)⟩,
   ⟨40,2,false,(6321/8000)⟩,
   ⟨39,1,false,(6321/8000)⟩,
   ⟨44,3,true,(473623/1000000)⟩,
   ⟨46,7,false,(687679/1000000)⟩,
   ⟨11,3,false,(6321/8000)⟩,
   ⟨26,11,true,(58851/500000)⟩,
   ⟨32,12,true,(58851/500000)⟩,
   ⟨12,11,false,(61329/100000)⟩,
   ⟨13,2,true,(94329/200000)⟩,
   ⟨22,0,false,(787867/1000000)⟩,
   ⟨27,1,true,(238229/500000)⟩,
   ⟨27,5,true,(58851/500000)⟩,
   ⟨28,7,true,(88277/250000)⟩,
   ⟨18,9,false,(172339/200000)⟩,
   ⟨14,8,true,(120053/500000)⟩,
   ⟨21,9,true,(117561/200000)⟩,
   ⟨35,4,true,(39571/200000)⟩,
   ⟨30,8,false,(587847/1000000)⟩,
   ⟨17,4,false,(130021/250000)⟩,
   ⟨17,5,false,(12147/62500)⟩,
   ⟨17,12,false,(4733/20000)⟩,
   ⟨17,13,true,(915691/1000000)⟩,
   ⟨19,6,true,(367631/1000000)⟩,
   ⟨40,2,false,(787867/1000000)⟩,
   ⟨39,1,false,(787867/1000000)⟩,
   ⟨44,3,true,(29623/62500)⟩,
   ⟨46,7,false,(342301/500000)⟩,
   ⟨11,3,false,(787867/1000000)⟩]

theorem midRootppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppp) : midRootppmpppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppp) : boxRootppmpppp.Holds x := by
  have hb := midRootppmpppp_sound S hp
  have hf := factorsRootppmpppp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(100861/125000)),((467889/1000000),(12833/15625)),((456467/1000000),(12833/15625)),((467889/1000000),(12833/15625)),((10731/62500),(295399/500000)),((113233/1000000),(217419/1000000)),((312439/1000000),(171459/200000)),((3397/10000),(149541/200000)),((56611/250000),(332807/500000)),((286727/500000),(86261/100000)),((356243/500000),1),((113233/1000000),(9588/15625)),((113233/1000000),(270779/1000000)),((8819/10000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(802267/1000000)),((235433/500000),(802267/1000000)),((92723/200000),(802267/1000000)),((235433/500000),(100861/125000)),((183371/1000000),(28747/50000)),((115257/1000000),(8029/40000)),((351899/1000000),(171459/200000)),((86443/250000),(713229/1000000)),((29207/125000),(60303/100000)),((11629/20000),(86261/100000)),((356243/500000),1),((115257/1000000),(9588/15625)),((115257/1000000),(265203/1000000)),((226851/250000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmpppp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((528203/1000000),(795353/1000000)),((47209/100000),(160161/200000)),((466601/1000000),(160161/200000)),((47209/100000),(160161/200000)),((94877/500000),(558921/1000000)),((116133/1000000),(198489/1000000)),((358311/1000000),(171459/200000)),((86941/250000),(43731/62500)),((117989/500000),(149761/250000)),((9119/15625),(86261/100000)),((356243/500000),1),((116133/1000000),(9588/15625)),((116133/1000000),(253539/1000000)),((227477/250000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppmpppp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((528203/1000000),(396331/500000)),((236383/500000),(795353/1000000)),((234329/500000),(396331/500000)),((236383/500000),(795353/1000000)),((38869/200000),(268129/500000)),((116929/1000000),(98083/500000)),((90899/250000),(171459/200000)),((350787/1000000),(695637/1000000)),((118933/500000),(14827/25000)),((73201/125000),(86261/100000)),((356243/500000),1),((116929/1000000),(9588/15625)),((116929/1000000),(243959/1000000)),((913149/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppmpppp.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((528203/1000000),(787867/1000000)),((59261/125000),(6321/8000)),((94329/200000),(6321/8000)),((473623/1000000),(6321/8000)),((98177/500000),(65979/125000)),((58663/500000),(19519/100000)),((7317/20000),(171459/200000)),((175989/500000),(687679/1000000)),((239041/1000000),(295253/500000)),((29331/50000),(862291/1000000)),((356243/500000),1),((58851/500000),(61329/100000)),((58851/500000),(239913/1000000)),((914479/1000000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppmpppp.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((528203/1000000),(787867/1000000)),((238229/500000),(787867/1000000)),((94329/200000),(787867/1000000)),((29623/62500),(787867/1000000)),((39571/200000),(130021/250000)),((58851/500000),(12147/62500)),((367631/1000000),(171459/200000)),((88277/250000),(342301/500000)),((120053/500000),(587847/1000000)),((117561/200000),(172339/200000)),((356243/500000),1),((58851/500000),(61329/100000)),((58851/500000),(4733/20000)),((915691/1000000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootppmpppp.drop 160).take 18) (by decide +kernel)
  exact b5

def combinationRootppmpppp : Combination := ⟨[.coordinate 7 true,.coordinate 13 false,.coordinate 4 false,.coordinate 0 true,.coordinate 3 false,.physical 38,.physical 39,.coordinate 8 false,.physical 40,.coordinate 9 false,.coordinate 1 true,.coordinate 11 false,.coordinate 12 true,.coordinate 0 false,.coordinate 2 true,.coordinate 8 true,.coordinate 10 false,.coordinate 1 false,.coordinate 3 true,.coordinate 9 true,.coordinate 4 true,.coordinate 6 true,.coordinate 7 false,.coordinate 5 true,.coordinate 6 false,.coordinate 12 false,.coordinate 5 false,.coordinate 13 true,.coordinate 2 false,.coordinate 10 true,.coordinate 11 true,.physical 32,.physical 12,.physical 13,.physical 16,.physical 9,.physical 27,.physical 25,.physical 6,.physical 24,.physical 5,.physical 15,.physical 14,.physical 21,.physical 35,.physical 30,.physical 36,.physical 29,.physical 33,.physical 17,.physical 7,.physical 8,.physical 19,.physical 31,.physical 49,.physical 0,.physical 45,.physical 1,.physical 46,.physical 47,.physical 3,.physical 48,.physical 4,.physical 51,.physical 10,.physical 11,.physical 41,.physical 42,.physical 43],
   [(3,[0,1]),
    (4,[1,2]),
    (2,[3,4,5]),
    (6,[3,4,6]),
    (6,[3,7,8]),
    (2,[3,5,9]),
    (1,[10,10,11]),
    (12,[10,12,13]),
    (1,[14,15,16]),
    (11,[12,13,14]),
    (3,[1,14,17]),
    (1,[16,18,19]),
    (14,[9,13,18]),
    (5,[8,20,21]),
    (10,[8,12,20]),
    (4,[4,8,20]),
    (1,[8,20,22]),
    (15,[8,21,23]),
    (4,[6,21,23]),
    (16,[0,17,23]),
    (13,[12,22,23]),
    (13,[6,12,23]),
    (28,[1,17,23]),
    (7,[4,6,23]),
    (13,[1,23,24]),
    (9,[5,22,23]),
    (13,[8,23,25]),
    (15,[1,13,21]),
    (14,[0,1,17]),
    (1,[0,4,6]),
    (8,[0,5,26]),
    (21,[12,13,15]),
    (11,[5,15,27]),
    (11,[5,15,28]),
    (83,[4,8,15]),
    (63,[1,17,19]),
    (63,[5,19,28]),
    (2,[1,16,19]),
    (28,[8,19,25]),
    (19,[6,19,25]),
    (10,[1,17,29]),
    (24,[1,4,29]),
    (1,[9,12,30]),
    (1,[1,17,30]),
    (1,[6,25,30]),
    (30,[12,16,28]),
    (2,[5,12,28]),
    (11,[8,12,22]),
    (10,[5,27,27]),
    (3,[13,16,27]),
    (2,[5,17,27]),
    (5,[4,8,27]),
    (2,[4,5,27]),
    (14,[5,22,27]),
    (5,[13,16,17]),
    (43,[1,13,17]),
    (28,[5,13,28]),
    (29,[4,13,16]),
    (9,[1,2,13]),
    (12,[5,13,26]),
    (2,[5,13,22]),
    (13,[1,13,25]),
    (51,[8,13,25]),
    (18,[5,8,13]),
    (3,[5,17,28]),
    (3,[1,4,17]),
    (3,[4,8,17]),
    (1,[8,17,22]),
    (1,[5,17,22]),
    (9,[9,16,17]),
    (8,[8,17,25]),
    (7,[1,7,28]),
    (2,[4,8,22]),
    (2,[1,4,7]),
    (13,[4,8,9]),
    (3,[4,5,9]),
    (16,[4,8,25]),
    (13,[4,6,8]),
    (6,[7,8,16]),
    (1,[1,7,11]),
    (5,[1,7,8]),
    (1,[5,9,11]),
    (9,[31]),
    (68,[14,31]),
    (11,[0,31]),
    (30,[15,31]),
    (52,[19,31]),
    (5,[29,31]),
    (32,[27,31]),
    (51,[13,31]),
    (11,[2,31]),
    (10,[15,32]),
    (11,[25,32]),
    (28,[33]),
    (6,[3,33]),
    (33,[23,33]),
    (1,[0,33]),
    (30,[15,33]),
    (63,[19,33]),
    (10,[27,33]),
    (1,[17,33]),
    (11,[2,33]),
    (1,[10,34]),
    (23,[15,34]),
    (24,[25,34]),
    (5,[1,35]),
    (14,[36]),
    (4,[21,36]),
    (32,[0,36]),
    (2,[12,36]),
    (4,[27,36]),
    (12,[13,36]),
    (33,[28,36]),
    (7,[4,36]),
    (18,[23,37]),
    (3,[19,37]),
    (1,[5,38]),
    (100,[39]),
    (32,[29,39]),
    (42,[27,39]),
    (3,[4,39]),
    (12,[25,39]),
    (1,[16,40]),
    (1,[23,41]),
    (1,[11,42]),
    (2,[6,42]),
    (38,[43]),
    (6,[3,43]),
    (80,[18,43]),
    (26,[29,43]),
    (35,[27,43]),
    (21,[25,43]),
    (6,[44]),
    (20,[27,44]),
    (15,[28,44]),
    (14,[45]),
    (9,[29,45]),
    (43,[27,45]),
    (33,[13,45]),
    (2,[17,45]),
    (49,[28,45]),
    (8,[46]),
    (11,[17,46]),
    (22,[4,46]),
    (45,[1,47]),
    (2,[1,48]),
    (11,[49]),
    (11,[10,49]),
    (14,[0,49]),
    (10,[5,50]),
    (1,[1,51]),
    (1,[3,52]),
    (2,[8,53]),
    (14,[1,54]),
    (42,[1,55]),
    (5,[5,55]),
    (2,[16,56]),
    (10,[1,56]),
    (2,[16,57]),
    (4,[20,58]),
    (1,[20,59]),
    (15,[1,60]),
    (24,[27,61]),
    (3,[9,61]),
    (3,[1,62]),
    (2,[1,63]),
    (21,[5,64]),
    (18,[6,64]),
    (38,[27,65]),
    (34,[28,65]),
    (3,[22,65]),
    (1,[1,66]),
    (3,[1,67]),
    (2,[5,67]),
    (1,[5,68])]⟩

theorem terminalRootppmpppp_checked : combinationRootppmpppp.check polynomialsRootppmpppp boxRootppmpppp = true := by decide +kernel

theorem caseRootppmpppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpppp) : False :=
  Combination.false_of_check (boxRootppmpppp_sound S hp) (factorsRootppmpppp_sound S hp) terminalRootppmpppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
