module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmp

/-! Exact signed and affine deductions for rootpmmpmmmpp. -/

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

def pathRootpmmpmmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) true]

def inputRootpmmpmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((40587/125000),(171459/200000)),((37733/200000),(78289/100000)),((3022/15625),(282723/500000)),((161731/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpp) : inputRootpmmpmmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))) (boxRootpmmpmmmp_sound S (scope_sound (earlier := pathRootpmmpmmmp) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpp : List SignStep := [
   .box (0,5,9) true (804337597/50000000000),
   .box (0,6,9) true (21309160019/250000000000),
   .box (1,3,5) false (-18689575503/500000000000),
   .box (1,4,5) false (-135835356893/1000000000000),
   .box (3,5,9) false (-149704411089/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(2,3,5),[6],7,Bracket.fact (3,5,7) false⟩ true (125835249963/200000000000) .box,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,0,6) true),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,3,4⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true),
   .capacity ⟨(0,2,3),[5,6],7,Bracket.fact (3,0,7) false⟩ true (773694375201/1000000000000) .box]

def tableRootpmmpmmmpp : List SFact := conclusions (initial ++ pathRootpmmpmmmpp) traceRootpmmpmmmpp

theorem signsRootpmmpmmmpp_checked :
    replaySigns inputRootpmmpmmmpp (initial ++ pathRootpmmpmmmpp) traceRootpmmpmmmpp = some tableRootpmmpmmmpp := by decide +kernel

theorem signsRootpmmpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpp) : AllHold (SFact.Holds V) tableRootpmmpmmmpp :=
  S.stage_signs hp (inputRootpmmpmmmpp_sound S hp) signsRootpmmpmmmpp_checked

def seedsRootpmmpmmmpp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 0,(7339/40000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 1,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [7],(279/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cap (0,1,5) false .box,(6785269967/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.ancestor ⟨235,false,(117539/200000)⟩ 2,(117539/200000)),
   (.cap (2,3,7) true .box,(707539070739/1000000000000))]

def ancestorsRootpmmpmmmpp : Array Endpoint := #[
   recordAt recordsGlobalFinal 123,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootpmmpmmmp 23]

theorem seedsRootpmmpmmmpp_checked :
    (seedsRootpmmpmmmpp.all (fun (b,v) => b.check inputRootpmmpmmmpp tableRootpmmpmmmpp ancestorsRootpmmpmmmpp v)) = true := by decide +kernel

theorem ancestorsRootpmmpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpp) : RecordsHold A ancestorsRootpmmpmmmpp := by
  intro i hi
  have h : i < 3 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpp) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootpmmpmmmp_sound S (scope_sound (earlier := pathRootpmmpmmmp) (later := pathRootpmmpmmmpp) (by decide +kernel) hp)) 23

def stepsRootpmmpmmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [24,6,28,3,51],⟨26,true,(31973/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,5,6⟩)) [24,8,33,3,50],⟨36,true,(124539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [10,36,23,22,12,34,48],⟨279,true,(5057/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [24,40,53],⟨26,false,(139039/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,8))) [25,3,42],⟨38,true,(367/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [54,14,22],⟨129,true,(14357/50000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [3],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [40,24,53,52,0,10],⟨136,true,(139107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,59,13,58,3],⟨26,true,(73363/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [47,54,22,14,58,2],⟨17,true,(111657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,0,1,false⟩) [49,36,22,18,37,39],⟨17,false,(411079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [13,61,20,58,38],⟨127,true,(99343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,57,60,43],⟨126,true,(7581/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,1,24,41],⟨136,true,(147851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [57,43,58],⟨19,true,(101701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [43,58,39],⟨129,false,(586137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [54,63,22],⟨129,true,(293483/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,6,7,1) true) [58,62],⟨27,true,(3321/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,65,64,58,3],⟨26,true,(169047/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,54,22,63,58,66],⟨17,true,(127351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [64,71,20,58,38],⟨127,true,(13257/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,68,70,43],⟨126,true,(129803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [68,43,58],⟨19,true,(27011/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [54,72,22],⟨129,true,(75049/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,65,73,58,3],⟨26,true,(87879/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,54,22,72,58,74],⟨17,true,(129663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [73,77,20,58,38],⟨127,true,(10789/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,75,3,43],⟨123,true,(117723/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,75,76,43],⟨126,true,(16673/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [79,36,23,22,12,34,48],⟨279,true,(25319/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [75,43,58],⟨19,true,(114757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [81,78,22],⟨129,true,(151083/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,65,80,58,3],⟨26,true,(178583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,81,22,78,58,82],⟨17,true,(131237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,82,9,58,43],⟨14,true,(6231/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [80,85,20,58,38],⟨127,true,(6799/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,83,3,43],⟨123,true,(472447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,83,84,43],⟨126,true,(134749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,86,24,41],⟨136,true,(37023/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [88,36,23,22,12,34,48],⟨279,true,(101463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [83,43,58],⟨19,true,(116727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [91,87,22],⟨129,true,(303247/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,90,89,58,3],⟨26,true,(8983/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,91,22,87,58,92],⟨17,true,(65889/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,92,9,58,43],⟨14,true,(20033/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [89,95,20,58,38],⟨127,true,(54559/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,93,3,43],⟨123,true,(4733/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,93,94,43],⟨126,true,(6767/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,96,24,41],⟨136,true,(4631/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [98,36,23,22,12,34,48],⟨279,true,(20313/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [93,43,58],⟨19,true,(7363/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [101,97,22],⟨129,true,(303683/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,100,99,58,3],⟨26,true,(90063/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,101,22,97,58,102],⟨17,true,(26409/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,102,9,58,43],⟨14,true,(50211/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [99,105,20,58,38],⟨127,true,(10927/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,103,3,43],⟨123,true,(118411/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,103,104,43],⟨126,true,(13559/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,106,24,41],⟨136,true,(74123/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [108,36,23,22,12,34,48],⟨279,true,(50803/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [103,43,58],⟨19,true,(29561/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [111,107,22],⟨129,true,(75969/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,110,109,58,3],⟨26,true,(180323/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,111,22,107,58,112],⟨17,true,(132157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,112,9,58,43],⟨14,true,(50263/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [109,115,20,58,38],⟨127,true,(109333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,113,3,43],⟨123,true,(118449/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,113,114,43],⟨126,true,(135697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,116,24,41],⟨136,true,(37067/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [118,36,23,22,12,34,48],⟨279,true,(813/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [113,43,58],⟨19,true,(118437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [121,117,22],⟨129,true,(151979/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,120,119,58,3],⟨26,true,(22551/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,121,22,117,58,122],⟨17,true,(66103/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,122,9,58,43],⟨14,true,(201143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [119,125,20,58,38],⟨127,true,(109361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,123,3,43],⟨123,true,(473861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,123,124,43],⟨126,true,(135743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,126,24,41],⟨136,true,(74139/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [128,36,23,22,12,34,48],⟨279,true,(101633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [123,43,58],⟨19,true,(118519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [131,127,22],⟨129,true,(151997/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,130,129,58,3],⟨26,true,(45111/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,131,22,127,58,132],⟨17,true,(132227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,7,9,true⟩) [50,33,27,24,131,34,36],⟨679,true,(47183/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [22,20,136],⟨169,true,(140183/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,132,9,58,43],⟨14,true,(100591/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [129,135,20,58,38],⟨127,true,(109373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,133,3,43],⟨123,true,(473889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,133,134,43],⟨126,true,(135763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,138,24,41],⟨136,true,(74141/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [140,36,23,22,12,34,48],⟨279,true,(25409/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [133,43,58],⟨19,true,(23711/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [143,139,22],⟨129,true,(304009/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,142,141,58,3],⟨26,true,(9023/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,143,22,139,58,144],⟨17,true,(33059/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,144,9,58,43],⟨14,true,(201199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [141,147,20,58,38],⟨127,true,(54689/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,145,3,43],⟨123,true,(473901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,145,146,43],⟨126,true,(33943/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,148,24,41],⟨136,true,(148283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [150,36,23,22,12,34,48],⟨279,true,(101637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [145,43,58],⟨19,true,(11857/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [153,149,22],⟨129,true,(60803/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,152,151,58,3],⟨26,true,(180467/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,153,22,149,58,154],⟨17,true,(1653/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,154,9,58,43],⟨14,true,(201207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [151,157,20,58,38],⟨127,true,(5469/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,155,3,43],⟨123,true,(236953/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,155,156,43],⟨126,true,(5431/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,158,24,41],⟨136,true,(37071/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [160,36,23,22,12,34,48],⟨279,true,(50819/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [155,58,39],⟨29,true,(597317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [155,43,58],⟨19,true,(7411/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [163,159,22],⟨129,true,(152009/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,162,161,58,3],⟨26,true,(180469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,1,true⟩) [67,163,22,159,58,165],⟨17,true,(132241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [49,36,22,18,161,27,30],⟨267,true,(101227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [4,165,9,58,43],⟨14,true,(201209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [161,168,20,58,38],⟨127,true,(109381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,7,9⟩)) [171,165,22,58,67],⟨17,true,(66121/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,166,167,43],⟨126,true,(135777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [26,9,32,164,45],⟨249,true,(115597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [58,31,11,53,170,24,41],⟨136,true,(29657/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [163,171,22],⟨129,true,(304019/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [46,24,175,173,58,3],⟨26,true,(180471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [173,172,20,58,38],⟨127,true,(54691/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [30,58,176,177,43],⟨126,true,(67889/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [163,178,22],⟨129,true,(15201/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [26,58,180,3,43],⟨123,true,(47391/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [180,43,58],⟨19,true,(118581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [179,182,137,58,67],⟨16,true,(359429/1000000)⟩⟩]

def recordsRootpmmpmmmpp : Array Endpoint := recordsThrough seedsRootpmmpmmmpp stepsRootpmmpmmmpp 132

theorem recordsRootpmmpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpp) : RecordsHold A recordsRootpmmpmmmpp := by
  have hsigns := signsRootpmmpmmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpp_sound S hp) (ancestorsRootpmmpmmmpp_sound S hp) seedsRootpmmpmmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpp stepsRootpmmpmmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmmpp stepsRootpmmpmmmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmmmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmmpp stepsRootpmmpmmmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmmmpp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmmpp stepsRootpmmpmmmpp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmmmpp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmmpp stepsRootpmmpmmmpp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmpmmmpp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmmmpp stepsRootpmmpmmmpp 132) :=
    S.run_area hsigns h4 (ss := (stepsRootpmmpmmmpp.drop 120).take 12) (by decide +kernel)
  exact h5

def factorsRootpmmpmmmpp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,3),5,0,3,true⟩,40,23,8,5,0,3,0⟩,[((-93/1000),[1,2]),((773694375201/1000000000000),[2,4]),((-773694375201/1000000000000),[5])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,46,24,175,179,58,0,3⟩,[((-93/1000),[0,1]),((-67889/500000),[1,2]),((219939895383/250000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,2,3,false⟩,46,24,175,179,181,0,0⟩,[((-93/1000),[0]),((93/1000),[0,1]),((196689895383/250000000000),[1,2]),((-219939895383/250000000000),[1,7]),((-219939895383/250000000000),[2,6]),((219939895383/250000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),7,4,9,false⟩,67,163,22,178,17,174,0⟩,[((50819/500000),[0,3]),((-50819/500000),[0,12]),((-93/1000),[1]),((93/1000),[1,13]),((-586137/1000000),[3,9]),((391499/1000000),[3,13]),((586137/1000000),[8]),((-586137/1000000),[8,13]),((586137/1000000),[9,12]),((-391499/1000000),[12])]⟩,
   ⟨.endpoint (0,2,6) true 55,[((139039/250000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (0,1,7) false 62,[((411079/1000000),[]),((-1),[0,8])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 25,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 24,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,5,6) false 27,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) true 169,[((-101227/1000000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 29,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 30,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 32,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (4,7,9) false 35,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,7) true 178,[((-54691/500000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,9) true 180,[((-15201/50000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,9) true 15,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,4,7) false 16,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 17,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 21,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 22,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,9) true 19,[((-279/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,6,7) true 20,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 137,[((-140183/500000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,3) true 3,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 69,[((-3321/8000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 177,[((-180471/1000000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 56,[((-367/1000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 8,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,2) false 58,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,9) false 182,[((-118581/1000000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,6) false 183,[((-359429/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (5,7,9) false 36,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),44,3⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),67,179⟩,[((-39792254793/500000000000),[]),((-5813/200000),[0,1]),((-106713/1000000),[0,6]),((67889/500000),[0,12]),((586137/1000000),[1,7]),((-34817/62500),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,2,6) [7] true (.standard 0),(1,6,9),(1,2,9),(2,6,9),true,true,true,(2697/5000),137,67⟩,[((-82166443071/500000000000),[]),((-140183/500000),[0,1]),((-46737/1000000),[0,6]),((327103/1000000),[0,12]),((2697/5000),[1,7]),((-129517/500000),[1,13]),((586137/1000000),[6,13]),((-586137/1000000),[7,12])]⟩]

def polynomialsRootpmmpmmmpp : List Polynomial := factorsRootpmmpmmmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpp) : ∀ p ∈ polynomialsRootpmmpmmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmpp_sound S hp) (signsRootpmmpmmmpp_sound S hp) (recordsRootpmmpmmmpp_sound S hp)
  decide +kernel

def midRootpmmpmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((40587/125000),(171459/200000)),((37733/200000),(78289/100000)),((3022/15625),(282723/500000)),((161731/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmpp : Box := [((830647/1000000),(169449/200000)),((25279/31250),(840829/1000000)),((830647/1000000),(169449/200000)),((797793/1000000),(840829/1000000)),((12203/31250),(56127/125000)),((108401/1000000),(43091/200000)),((191583/250000),(787197/1000000)),((109197/500000),(30773/125000)),((274613/1000000),(288793/1000000)),((711637/1000000),(723299/1000000)),((485589/500000),1),((108401/1000000),(73809/500000)),((263009/1000000),(308777/1000000)),((98813/100000),1)]

def cutsRootpmmpmmmpp : List Cut := [
   ⟨26,1,true,(197213/250000)⟩,
   ⟨26,2,true,(789139/1000000)⟩,
   ⟨33,0,true,(789139/1000000)⟩,
   ⟨31,11,false,(512759/1000000)⟩,
   ⟨34,12,true,(134787/1000000)⟩,
   ⟨8,10,true,(919943/1000000)⟩,
   ⟨8,11,false,(43931/100000)⟩,
   ⟨17,12,true,(30053/200000)⟩,
   ⟨18,13,true,(909341/1000000)⟩,
   ⟨20,0,false,(872459/1000000)⟩,
   ⟨20,3,true,(591313/1000000)⟩,
   ⟨20,12,false,(54799/125000)⟩,
   ⟨20,13,true,(232729/250000)⟩,
   ⟨23,5,false,(449497/1000000)⟩,
   ⟨23,12,true,(217879/1000000)⟩,
   ⟨30,7,true,(205211/1000000)⟩,
   ⟨4,7,false,(35251/50000)⟩,
   ⟨25,7,false,(112391/200000)⟩,
   ⟨35,6,true,(102993/250000)⟩,
   ⟨9,6,false,(425369/500000)⟩,
   ⟨27,9,true,(472033/1000000)⟩,
   ⟨15,9,false,(26857/31250)⟩,
   ⟨5,8,false,(520921/1000000)⟩,
   ⟨19,9,false,(842257/1000000)⟩,
   ⟨13,6,true,(544081/1000000)⟩,
   ⟨36,8,false,(440763/1000000)⟩,
   ⟨21,9,true,(281403/500000)⟩,
   ⟨39,2,false,(872459/1000000)⟩,
   ⟨38,1,false,(872459/1000000)⟩,
   ⟨41,2,true,(411133/500000)⟩,
   ⟨41,10,true,(47397/50000)⟩,
   ⟨42,6,true,(549987/1000000)⟩,
   ⟨43,6,true,(290951/500000)⟩,
   ⟨40,4,false,(113711/200000)⟩,
   ⟨6,0,true,(411133/500000)⟩,
   ⟨7,3,false,(872459/1000000)⟩,
   ⟨0,5,false,(413313/1000000)⟩,
   ⟨1,7,true,(213827/1000000)⟩,
   ⟨3,9,false,(819219/1000000)⟩,
   ⟨28,11,true,(21319/200000)⟩,
   ⟨26,1,true,(198863/250000)⟩,
   ⟨8,11,false,(208899/500000)⟩,
   ⟨14,2,false,(174277/200000)⟩,
   ⟨14,12,false,(19939/50000)⟩,
   ⟨18,13,true,(235617/250000)⟩,
   ⟨20,0,false,(34317/40000)⟩,
   ⟨20,3,true,(185283/250000)⟩,
   ⟨20,12,false,(174603/500000)⟩,
   ⟨20,13,true,(486623/500000)⟩,
   ⟨29,5,true,(21319/200000)⟩,
   ⟨23,5,false,(156343/500000)⟩,
   ⟨23,12,true,(49729/200000)⟩,
   ⟨25,7,false,(113099/250000)⟩,
   ⟨9,6,false,(207987/250000)⟩,
   ⟨22,9,false,(780281/1000000)⟩,
   ⟨13,6,true,(127367/200000)⟩,
   ⟨32,4,true,(114527/500000)⟩,
   ⟨36,8,false,(353423/1000000)⟩,
   ⟨21,9,true,(653547/1000000)⟩,
   ⟨24,8,true,(98397/500000)⟩,
   ⟨39,2,false,(34317/40000)⟩,
   ⟨38,1,false,(34317/40000)⟩,
   ⟨41,2,true,(830647/1000000)⟩,
   ⟨41,10,true,(485589/500000)⟩,
   ⟨43,6,true,(654231/1000000)⟩,
   ⟨40,4,false,(525781/1000000)⟩,
   ⟨6,0,true,(830647/1000000)⟩,
   ⟨7,3,false,(34317/40000)⟩,
   ⟨1,7,true,(108003/500000)⟩,
   ⟨2,6,false,(829593/1000000)⟩,
   ⟨28,11,true,(108401/1000000)⟩,
   ⟨26,1,true,(25279/31250)⟩,
   ⟨8,11,false,(185599/500000)⟩,
   ⟨14,2,false,(1067/1250)⟩,
   ⟨14,3,true,(47491/62500)⟩,
   ⟨14,12,false,(331221/1000000)⟩,
   ⟨20,0,false,(847361/1000000)⟩,
   ⟨20,3,true,(797793/1000000)⟩,
   ⟨20,12,false,(308777/1000000)⟩,
   ⟨20,13,true,(98813/100000)⟩,
   ⟨29,5,true,(108401/1000000)⟩,
   ⟨23,4,true,(330593/1000000)⟩,
   ⟨23,5,false,(43091/200000)⟩,
   ⟨23,12,true,(263009/1000000)⟩,
   ⟨12,6,false,(791257/1000000)⟩,
   ⟨25,7,false,(71327/200000)⟩,
   ⟨22,8,true,(217209/1000000)⟩,
   ⟨22,9,false,(723299/1000000)⟩,
   ⟨16,8,true,(3691/15625)⟩,
   ⟨13,6,true,(176503/250000)⟩,
   ⟨36,4,true,(12203/31250)⟩,
   ⟨36,8,false,(288793/1000000)⟩,
   ⟨21,0,false,(169449/200000)⟩,
   ⟨21,8,true,(273111/1000000)⟩,
   ⟨21,9,true,(711637/1000000)⟩,
   ⟨21,11,false,(73809/500000)⟩,
   ⟨24,6,false,(787197/1000000)⟩,
   ⟨24,7,false,(30773/125000)⟩,
   ⟨24,8,true,(274613/1000000)⟩,
   ⟨10,4,false,(56127/125000)⟩,
   ⟨11,1,false,(840829/1000000)⟩,
   ⟨11,6,true,(191583/250000)⟩,
   ⟨11,7,true,(109197/500000)⟩,
   ⟨39,2,false,(169449/200000)⟩,
   ⟨37,3,false,(840829/1000000)⟩]

theorem midRootpmmpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpp) : midRootpmmpmmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpp) : boxRootpmmpmmmpp.Holds x := by
  have hb := midRootpmmpmmmpp_sound S hp
  have hf := factorsRootpmmpmmmpp_sound S hp
  have b0 : Box.Holds [((789139/1000000),(872459/1000000)),((197213/250000),(872459/1000000)),((411133/500000),(872459/1000000)),((591313/1000000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449497/1000000)),((549987/1000000),(425369/500000)),((205211/1000000),(112391/200000)),((3022/15625),(440763/1000000)),((281403/500000),(842257/1000000)),((47397/50000),1),((105749/1000000),(43931/100000)),((217879/1000000),(54799/125000)),((232729/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((411133/500000),(34317/40000)),((198863/250000),(34317/40000)),((830647/1000000),(34317/40000)),((185283/250000),(872459/1000000)),((114527/500000),(113711/200000)),((21319/200000),(156343/500000)),((127367/200000),(207987/250000)),((213827/1000000),(113099/250000)),((98397/500000),(353423/1000000)),((653547/1000000),(780281/1000000)),((485589/500000),1),((21319/200000),(208899/500000)),((49729/200000),(174603/500000)),((486623/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmmmpp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((830647/1000000),(169449/200000)),((25279/31250),(34317/40000)),((830647/1000000),(1067/1250)),((797793/1000000),(34317/40000)),((12203/31250),(525781/1000000)),((108401/1000000),(43091/200000)),((176503/250000),(791257/1000000)),((108003/500000),(71327/200000)),((273111/1000000),(288793/1000000)),((711637/1000000),(723299/1000000)),((485589/500000),1),((108401/1000000),(73809/500000)),((263009/1000000),(308777/1000000)),((98813/100000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmmmpp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((830647/1000000),(169449/200000)),((25279/31250),(840829/1000000)),((830647/1000000),(169449/200000)),((797793/1000000),(840829/1000000)),((12203/31250),(56127/125000)),((108401/1000000),(43091/200000)),((191583/250000),(787197/1000000)),((109197/500000),(30773/125000)),((274613/1000000),(288793/1000000)),((711637/1000000),(723299/1000000)),((485589/500000),1),((108401/1000000),(73809/500000)),((263009/1000000),(308777/1000000)),((98813/100000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmpmmmpp.drop 96).take 9) (by decide +kernel)
  exact b3

theorem terminalRootpmmpmmmpp_checked : emptyBox polynomialsRootpmmpmmmpp[41]! boxRootpmmpmmmpp = true := by decide +kernel

theorem caseRootpmmpmmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpp) : False :=
  by
  apply emptyBox_sound terminalRootpmmpmmmpp_checked (boxRootpmmpmmmpp_sound S hp)
  apply factorsRootpmmpmmmpp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmpmmmpp) (n := 41) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
