module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootmppmppp

/-! Exact signed and affine deductions for rootmppmpppp. -/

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

def pathRootmppmpppp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (3,5,6) true,Bracket.fact (0,5,9) true,Bracket.fact (1,3,7) true]

def inputRootmppmpppp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((40967/100000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(562503/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(723949/1000000)),((37733/200000),(34613/50000)),((3556/15625),(857179/1000000)),((6571/20000),(86261/100000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppp) : inputRootmppmpppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootmppmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmpppp) (by decide +kernel) hp))) (boxRootmppmppp_sound S (scope_sound (earlier := pathRootmppmppp) (later := pathRootmppmpppp) (by decide +kernel) hp))
  exact b₀

def traceRootmppmpppp : List SignStep := [
   .box (0,6,9) true (4501615327/50000000000),
   .box (1,3,5) false (6593347799/100000000000),
   .box (1,4,5) false (-70853802893/1000000000000),
   .box (2,3,5) true (-8622956999/100000000000),
   .box (2,4,5) true (39123546893/1000000000000),
   .box (3,5,9) false (-1654243659/100000000000),
   .box (4,5,8) true (-34039741711/1000000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(1,2,9),[6],7,Bracket.fact (2,9,7) false⟩ true (292599481/500000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,1,4,5,6⟩ (Bracket.fact (7,4,5) true)]

def tableRootmppmpppp : List SFact := conclusions (initial ++ pathRootmppmpppp) traceRootmppmpppp

theorem signsRootmppmpppp_checked :
    replaySigns inputRootmppmpppp (initial ++ pathRootmppmpppp) traceRootmppmpppp = some tableRootmppmpppp := by decide +kernel

theorem signsRootmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppp) : AllHold (SFact.Holds V) tableRootmppmpppp :=
  S.stage_signs hp (inputRootmppmpppp_sound S hp) signsRootmppmpppp_checked

def seedsRootmppmpppp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(142141957/500000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,6],(347/500)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (0,8,9) true,(109369581401/250000000000)),
   (.floor (1,2,3) true,(44394910913/100000000000)),
   (.floor (1,2,4) true,(5547794107/12500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(6863588773/25000000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,5,9) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,5) true [7],(279/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,5,9) false [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(83218646823/100000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(292599481/500000000)),
   (.cap (1,3,9) true .box,(21775075523/50000000000)),
   (.cap (1,4,9) true .box,(11838069/50000000)),
   (.cap (1,8,9) true .box,(286962988481/500000000000)),
   (.cap (2,3,4) true .box,(556176187071/1000000000000)),
   (.cap (2,4,5) true .box,(773729599997/1000000000000)),
   (.cap (2,4,8) false .box,(234875238111/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,4,5) true .box,(707351752549/1000000000000)),
   (.cap (3,4,9) true .box,(4764639741/10000000000))]

def ancestorsRootmppmpppp : Array Endpoint := #[
   ]

theorem seedsRootmppmpppp_checked :
    (seedsRootmppmpppp.all (fun (b,v) => b.check inputRootmppmpppp tableRootmppmpppp ancestorsRootmppmpppp v)) = true := by decide +kernel

def stepsRootmppmpppp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,5⟩)) [13,3,15,1,41],⟨135,true,(8549/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [32,0,16,8,46],⟨26,true,(11677/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [26,16,32,13,46],⟨236,true,(114183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [26,21,36,18,47],⟨249,true,(118207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 4 9)) [19,32,36,16,21,58,47],⟨246,true,(51911/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 4)) [1,40,19,11,2,38,43],⟨167,true,(70253/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,57,11],⟨27,true,(11651/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [60,45,16],⟨146,false,(341309/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,16,61],⟨127,true,(163253/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [58,27,37],⟨235,true,(300183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [19],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [13],⟨134,false,(556051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,8,9⟩)) [25,18,26,17,66],⟨289,true,(5689/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [59,4,21,8,46],⟨49,true,(32269/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 6)) [33,16,37,14,34,15,66],⟨456,true,(64611/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 4 9)) [5,23,59,3,69,15,42],⟨145,true,(99539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [60,27,70],⟨245,true,(81511/250000)⟩⟩]

def recordsRootmppmpppp : Array Endpoint := recordsThrough seedsRootmppmpppp stepsRootmppmpppp 17

theorem recordsRootmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppp) : RecordsHold A recordsRootmppmpppp := by
  have hsigns := signsRootmppmpppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmpppp_sound S hp) records_empty seedsRootmppmpppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmpppp stepsRootmppmpppp 17) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmpppp.drop 0).take 17) (by decide +kernel)
  exact h0

def factorsRootmppmpppp : List PhysicalFactor := [
   ⟨.quadArea (4,9,1,2) true (.original (.scalar 53)) [6] 21 59 14 18,[((-10993251/1000000000),[]),((-6710294107/12500000000),[0,1]),((-2961330893/12500000000),[0,3]),((77373/100000),[0,12]),((6710294107/12500000000),[1,13]),((2961330893/12500000000),[3,13]),((-2961330893/12500000000),[12])]⟩,
   ⟨.elementary 6,[((32/125),[]),((-1),[0,1]),(1,[0,3]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.endpoint (2,3,4) true 50,[((-443823812929/1000000000000),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,4,8) false 52,[((234875238111/500000000000),[]),(1,[1]),((-1),[1,11]),(1,[3,11]),((-1),[10])]⟩,
   ⟨.endpoint (1,2,3) true 66,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,3,4) true 67,[((-443949/1000000),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (1,4,6) false 63,[((341309/500000),[]),((-1),[0,3]),(1,[0,6]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,3,8) false 25,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 58,[((-114183/1000000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,5) true 72,[((-81511/250000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,5,7) false 28,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,9) false 29,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (2,5,6) false 27,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,8) false 31,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) false 32,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 35,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,6) true 34,[((721/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,6) true 37,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (4,6,7) true 40,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,3) true 13,[((-44394910913/100000000000),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,7) true 64,[((-163253/500000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,5) false 15,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,2,6) true 16,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) true 20,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,9) true 21,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,5,6) true 22,[((-93/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (0,2,7) true 62,[((-11651/31250),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 6,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 57,[((-11677/62500),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,4,7) false 9,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,9) true 10,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,6,7) true 11,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (4,9,0,2,3) true false (.original (.scalar 55)),[((-5465360259/10000000000),[]),((5465360259/10000000000),[1]),((4764639741/10000000000),[1,2]),((-1023/1000),[1,13]),((5465360259/10000000000),[2,3]),((-1023/1000),[2,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (1,0,2,4,9) true true (.original (.scalar 48)),[((1023/1000),[0,3]),((-39311931/50000000),[0,12])]⟩,
   ⟨.pentagon (4,9,0,2,8) true true (.original (.scalar 52)),[((1023/1000),[1]),((-1023/1000),[1,13]),((276624761889/500000000000),[3,11]),((234875238111/500000000000),[3,13]),((-276624761889/500000000000),[10]),((276624761889/500000000000),[10,13]),((-276624761889/500000000000),[11,12]),((-234875238111/500000000000),[12])]⟩,
   ⟨.pentagon (4,1,0,8,3) true false (.original (.scalar 67)),[((-466949/1000000),[]),((1023/1000),[0]),((-1023/1000),[0,10]),((466949/1000000),[2,3]),((556051/1000000),[2,10]),((-466949/1000000),[3,11]),((466949/1000000),[10]),((-556051/1000000),[11])]⟩,
   ⟨.pentagon (9,1,0,8,3) true false (.original (.scalar 47)),[((1023/1000),[0]),((-1023/1000),[0,10]),((21775075523/50000000000),[2,10]),((29374924477/50000000000),[2,12]),((29374924477/50000000000),[10,13]),((-21775075523/50000000000),[11]),((-29374924477/50000000000),[11,12]),((-29374924477/50000000000),[13])]⟩,
   ⟨.pentagon (8,3,4,9,1) true true (.original (.scalar 49)),[((-224537011519/500000000000),[0]),((224537011519/500000000000),[0,10]),((286962988481/500000000000),[2,10]),((-1023/1000),[2,12]),((-1023/1000),[10,13]),((-286962988481/500000000000),[11]),((1023/1000),[11,12]),((1023/1000),[13])]⟩,
   ⟨.relation (.quad (1,2,3,9) [6] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,2]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,5,2,8) [6] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,2,7,9) [6] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,9]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (1,8,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,3,4,5) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,3]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.relation (.quad (3,4,6,8) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,7]),((-1),[6]),(1,[6,11]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.quadSupport (8,9,0,2) false (.original (.scalar 44)) [5,6] (.opposite [] [5,6] (139/10)),[((98882127321/100000000000),[1,11]),((30387872679/100000000000),[1,13]),((-30387872679/100000000000),[10,13]),((30387872679/100000000000),[11,12])]⟩,
   ⟨.quadSupport (5,3,4,1) false (.original (.scalar 54)) [7] (.opposite [] [7] (149/20)),[((14501752549/1000000000000),[0]),((13857/20000),[0,3]),((-707351752549/1000000000000),[0,4]),((14501752549/1000000000000),[2,4]),((-13857/20000),[3,5]),((13857/20000),[4]),((-14501752549/1000000000000),[5])]⟩,
   ⟨.quadSupport (3,4,5,2) false (.original (.scalar 54)) [6,7] (.opposite [6] [6] 12),[((-408648247451/1000000000000),[]),((408648247451/1000000000000),[1]),((707351752549/1000000000000),[1,2]),((-279/250),[1,5]),((408648247451/1000000000000),[2,3]),((-279/250),[2,4]),((279/250),[5])]⟩,
   ⟨.quadSupport (2,4,9,5) true (.original (.scalar 51)) [6] (.opposite [6] [] (149/20)),[((80879599997/1000000000000),[1]),((-80879599997/1000000000000),[1,13]),((-13857/20000),[3,5]),((773729599997/1000000000000),[3,13]),((13857/20000),[4]),((-13857/20000),[4,13]),((13857/20000),[5,12]),((-773729599997/1000000000000),[12])]⟩,
   ⟨.quadSupport (5,2,4,9) false (.original (.scalar 51)) [6] (.standard 0),[((-234329599997/1000000000000),[1,5]),((234329599997/1000000000000),[1,13]),((-2697/5000),[3,5]),((2697/5000),[3,13]),((2697/5000),[4]),((-773729599997/1000000000000),[4,13]),((773729599997/1000000000000),[5,12]),((-2697/5000),[12])]⟩]

def polynomialsRootmppmpppp : List Polynomial := factorsRootmppmpppp.map PhysicalFactor.polynomial

theorem factorsRootmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppp) : ∀ p ∈ polynomialsRootmppmpppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmpppp_sound S hp) (signsRootmppmpppp_sound S hp) (recordsRootmppmpppp_sound S hp)
  decide +kernel

def midRootmppmpppp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((40967/100000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(562503/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(723949/1000000)),((37733/200000),(34613/50000)),((3556/15625),(857179/1000000)),((6571/20000),(86261/100000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootmppmpppp : Box := [((347/500),(87511/100000)),((347/500),(850869/1000000)),((413217/1000000),(146581/200000)),((410193/1000000),(850869/1000000)),((3321/31250),(20993/40000)),((6831/62500),(599997/1000000)),((134643/500000),(13421/20000)),((219571/1000000),(18123/31250)),((55517/125000),(857179/1000000)),((273159/500000),(86261/100000)),((34661/40000),1),((6831/62500),(53623/125000)),((3321/31250),(227731/500000)),((420759/500000),1)]

def cutsRootmppmpppp : List Cut := [
   ⟨4,2,false,(146581/200000)⟩,
   ⟨29,7,true,(53111/250000)⟩,
   ⟨26,9,true,(211971/500000)⟩,
   ⟨20,8,true,(128403/500000)⟩,
   ⟨14,6,false,(43523/62500)⟩,
   ⟨17,7,false,(583787/1000000)⟩,
   ⟨23,9,true,(271639/500000)⟩,
   ⟨9,4,false,(138349/250000)⟩,
   ⟨10,4,false,(276637/500000)⟩,
   ⟨30,8,true,(315543/1000000)⟩,
   ⟨46,8,true,(318541/1000000)⟩,
   ⟨47,11,false,(573969/1000000)⟩,
   ⟨49,4,false,(550643/1000000)⟩,
   ⟨7,1,false,(13308/15625)⟩,
   ⟨7,10,true,(216261/250000)⟩,
   ⟨7,11,false,(53623/125000)⟩,
   ⟨28,5,true,(109191/1000000)⟩,
   ⟨29,7,true,(1371/6250)⟩,
   ⟨14,6,false,(671791/1000000)⟩,
   ⟨18,8,true,(6771/15625)⟩,
   ⟨17,7,false,(290067/500000)⟩,
   ⟨9,4,false,(108461/200000)⟩,
   ⟨11,4,false,(264723/500000)⟩,
   ⟨35,3,false,(13308/15625)⟩,
   ⟨27,11,true,(109191/1000000)⟩,
   ⟨7,1,false,(425447/500000)⟩,
   ⟨7,2,true,(51639/125000)⟩,
   ⟨7,10,true,(866481/1000000)⟩,
   ⟨24,0,false,(109417/125000)⟩,
   ⟨24,13,true,(84117/100000)⟩,
   ⟨28,5,true,(6831/62500)⟩,
   ⟨32,4,true,(26561/250000)⟩,
   ⟨29,7,true,(219571/1000000)⟩,
   ⟨14,6,false,(671069/1000000)⟩,
   ⟨18,8,true,(439659/1000000)⟩,
   ⟨17,7,false,(18123/31250)⟩,
   ⟨23,9,true,(136557/250000)⟩,
   ⟨9,4,false,(525341/1000000)⟩,
   ⟨35,3,false,(425447/500000)⟩,
   ⟨27,11,true,(6831/62500)⟩,
   ⟨31,12,true,(26561/250000)⟩,
   ⟨7,1,false,(850869/1000000)⟩,
   ⟨7,2,true,(413217/1000000)⟩,
   ⟨7,10,true,(34661/40000)⟩,
   ⟨24,0,false,(87511/100000)⟩,
   ⟨24,3,true,(82033/200000)⟩,
   ⟨24,13,true,(26297/31250)⟩,
   ⟨32,4,true,(3321/31250)⟩,
   ⟨14,6,false,(13421/20000)⟩,
   ⟨18,8,true,(444009/1000000)⟩,
   ⟨23,9,true,(273159/500000)⟩,
   ⟨9,4,false,(13121/25000)⟩,
   ⟨35,3,false,(850869/1000000)⟩,
   ⟨31,12,true,(3321/31250)⟩,
   ⟨24,3,true,(410193/1000000)⟩,
   ⟨24,13,true,(420759/500000)⟩,
   ⟨18,8,true,(55517/125000)⟩,
   ⟨9,4,false,(20993/40000)⟩]

theorem midRootmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppp) : midRootmppmpppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmpppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmpppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppp) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppp) : boxRootmppmpppp.Holds x := by
  have hb := midRootmppmpppp_sound S hp
  have hf := factorsRootmppmpppp_sound S hp
  have b0 : Box.Holds [((347/500),(109417/125000)),((347/500),(425447/500000)),((51639/125000),(146581/200000)),((409631/1000000),(13308/15625)),((26561/250000),(264723/500000)),((6831/62500),(599997/1000000)),((134643/500000),(671791/1000000)),((1371/6250),(290067/500000)),((6771/15625),(857179/1000000)),((271639/500000),(86261/100000)),((866481/1000000),1),((109191/1000000),(53623/125000)),((10571/100000),(227731/500000)),((84117/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmpppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(87511/100000)),((347/500),(850869/1000000)),((413217/1000000),(146581/200000)),((410193/1000000),(850869/1000000)),((3321/31250),(20993/40000)),((6831/62500),(599997/1000000)),((134643/500000),(13421/20000)),((219571/1000000),(18123/31250)),((55517/125000),(857179/1000000)),((273159/500000),(86261/100000)),((34661/40000),1),((6831/62500),(53623/125000)),((3321/31250),(227731/500000)),((420759/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmpppp.drop 32).take 26) (by decide +kernel)
  exact b1

def combinationRootmppmpppp : Combination := ⟨[.coordinate 12 true,.coordinate 10 false,.coordinate 1 false,.coordinate 8 false,.physical 36,.coordinate 0 true,.coordinate 12 false,.coordinate 1 true,.coordinate 13 false,.coordinate 2 true,.coordinate 3 true,.coordinate 4 true,.coordinate 11 true,.physical 35,.coordinate 2 false,.coordinate 3 false,.coordinate 6 false,.coordinate 5 false,.coordinate 5 true,.coordinate 6 true,.physical 37,.coordinate 7 true,.coordinate 8 true,.coordinate 9 false,.coordinate 4 false,.coordinate 13 true,.coordinate 0 false,.coordinate 9 true,.coordinate 10 true,.physical 7,.physical 3,.physical 2,.physical 19,.physical 5,.physical 24,.physical 21,.physical 29,.physical 13,.physical 16,.physical 22,.physical 6,.physical 8,.physical 15,.coordinate 7 false,.physical 34,.physical 14,.physical 18,.physical 17,.physical 33,.physical 23,.physical 25,.physical 12,.physical 1,.physical 51,.physical 44,.physical 0,.physical 45,.physical 52,.physical 48,.physical 53,.physical 54,.physical 55,.physical 50,.physical 40,.physical 38,.physical 39,.physical 41,.physical 42,.physical 43],
   [(22,[0,1]),
    (33,[1,2]),
    (78,[3,4]),
    (366,[5,5,6]),
    (452,[5,6,7]),
    (87,[5,7,8]),
    (6,[1,5,9]),
    (254,[5,6,9]),
    (432,[5,8,10]),
    (562,[2,5,11]),
    (57,[5,6,11]),
    (85,[5,6,12]),
    (209,[2,5,13]),
    (181,[5,13,14]),
    (57,[3,5,15]),
    (196,[5,6,16]),
    (26,[3,5,13]),
    (76,[5,6,6]),
    (23,[5,6,13]),
    (121,[7,7,17]),
    (51,[7,7,8]),
    (365,[7,9,16]),
    (59,[7,8,10]),
    (117,[7,14,18]),
    (269,[3,7,18]),
    (259,[6,7,18]),
    (83,[4,7,18]),
    (289,[7,19,20]),
    (1000,[7,8,21]),
    (152,[4,7,21]),
    (22,[7,20,22]),
    (89,[6,7,12]),
    (106,[7,15,23]),
    (43,[7,23,24]),
    (238,[7,8,24]),
    (14,[7,8,17]),
    (44,[7,8,16]),
    (58,[7,13,23]),
    (30,[6,7,8]),
    (26,[7,8,20]),
    (157,[3,9,11]),
    (169,[8,9,11]),
    (778,[6,9,21]),
    (121,[0,1,9]),
    (59,[4,9,24]),
    (178,[6,9,17]),
    (6,[1,4,9]),
    (94,[8,10,11]),
    (205,[8,10,21]),
    (63,[4,10,21]),
    (19,[8,10,25]),
    (30,[8,10,16]),
    (76,[6,8,10]),
    (99,[8,10,13]),
    (4,[8,11,26]),
    (83,[2,8,11]),
    (43,[11,13,23]),
    (65,[6,13,18]),
    (61,[4,13,18]),
    (1,[0,8,19]),
    (12,[2,13,21]),
    (30,[13,15,21]),
    (225,[13,21,24]),
    (106,[6,6,21]),
    (564,[4,6,21]),
    (58,[13,13,27]),
    (35,[4,26,28]),
    (32,[0,1,26]),
    (9,[2,8,25]),
    (76,[4,6,25]),
    (191,[4,15,26]),
    (44,[4,24,26]),
    (53,[4,13,26]),
    (187,[13,13,14]),
    (157,[4,13,14]),
    (156,[3,4,24]),
    (104,[6,8,16]),
    (25,[6,16,20]),
    (96,[13,16,20]),
    (90,[3,13,20]),
    (120,[13,13,20]),
    (152,[7,29]),
    (121,[0,29]),
    (38,[25,29]),
    (173,[26,29]),
    (169,[16,29]),
    (17,[8,30]),
    (127,[8,31]),
    (39,[1,32]),
    (10,[1,33]),
    (330,[8,33]),
    (134,[4,33]),
    (366,[5,34]),
    (147,[7,34]),
    (376,[9,34]),
    (120,[10,34]),
    (30,[11,34]),
    (205,[21,34]),
    (38,[28,34]),
    (24,[25,34]),
    (257,[17,34]),
    (217,[16,34]),
    (76,[6,34]),
    (70,[14,35]),
    (152,[16,35]),
    (82,[3,35]),
    (47,[20,35]),
    (137,[8,36]),
    (50,[4,36]),
    (137,[4,37]),
    (395,[27,38]),
    (5,[13,38]),
    (302,[39]),
    (267,[9,39]),
    (187,[22,39]),
    (75,[28,39]),
    (359,[25,39]),
    (6,[26,39]),
    (36,[2,39]),
    (283,[15,39]),
    (550,[24,39]),
    (109,[6,39]),
    (6,[4,40]),
    (169,[1,41]),
    (774,[8,41]),
    (267,[4,41]),
    (343,[42]),
    (48,[2,42]),
    (84,[15,42]),
    (268,[24,42]),
    (395,[42,43]),
    (26,[10,44]),
    (225,[11,44]),
    (270,[45]),
    (359,[5,45]),
    (44,[7,45]),
    (778,[9,45]),
    (549,[24,45]),
    (106,[6,45]),
    (187,[46]),
    (395,[14,46]),
    (26,[15,46]),
    (225,[24,46]),
    (343,[47]),
    (117,[7,47]),
    (287,[10,47]),
    (25,[0,47]),
    (4,[25,47]),
    (187,[3,47]),
    (95,[48]),
    (178,[9,48]),
    (65,[10,48]),
    (19,[26,48]),
    (11,[2,48]),
    (549,[16,48]),
    (81,[49]),
    (154,[15,49]),
    (238,[24,49]),
    (187,[16,49]),
    (20,[13,49]),
    (59,[50]),
    (30,[15,50]),
    (81,[6,50]),
    (257,[10,51]),
    (4,[25,51]),
    (109,[2,51]),
    (187,[3,51]),
    (605,[6,51]),
    (10,[1,52]),
    (105,[8,52]),
    (66,[8,53]),
    (14,[8,54]),
    (159,[1,55]),
    (6,[56]),
    (53,[0,56]),
    (10,[25,56]),
    (3,[26,56]),
    (56,[2,56]),
    (75,[16,56]),
    (371,[8,57]),
    (186,[19,58]),
    (219,[13,58]),
    (52,[4,59]),
    (146,[4,60]),
    (177,[4,61]),
    (137,[5,62]),
    (107,[7,62]),
    (11,[8,63]),
    (35,[4,64]),
    (84,[8,65]),
    (50,[8,66]),
    (24,[8,67]),
    (83,[4,68])]⟩

theorem terminalRootmppmpppp_checked : combinationRootmppmpppp.check polynomialsRootmppmpppp boxRootmppmpppp = true := by decide +kernel

theorem caseRootmppmpppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmpppp) : False :=
  Combination.false_of_check (boxRootmppmpppp_sound S hp) (factorsRootmppmpppp_sound S hp) terminalRootmppmpppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
