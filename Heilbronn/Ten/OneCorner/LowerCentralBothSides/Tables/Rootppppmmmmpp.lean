module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmmmp

/-! Exact signed and affine deductions for rootppppmmmmpp. -/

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

def pathRootppppmmmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (3,6,7) false,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) true]

def inputRootppppmmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((410281/1000000),(10993/12500)),((109453/1000000),(520417/1000000)),((155707/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(283433/500000)),((252513/500000),(857179/1000000)),((369739/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590007/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpp) : inputRootppppmmmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmpp) (by decide +kernel) hp))) (boxRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmmmpp : List SignStep := [
   .box (0,5,9) true (82909501791/1000000000000),
   .box (0,6,9) true (-27456800111/250000000000),
   .box (0,7,9) true (-48345456371/250000000000),
   .box (1,4,5) false (11498918319/1000000000000),
   .box (2,3,5) true (-858052833/1000000000000),
   .box (2,5,7) false (91902241503/1000000000000),
   .box (3,5,9) false (-44955846297/1000000000000),
   .box (3,6,9) false (4324615609/200000000000),
   .box (4,5,8) true (-6238823317/1000000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 3 4 true ⟨(2,5,7),[],4,Bracket.fact (5,7,4) true⟩,
   .extreme 4 9 true ⟨(2,5,7),[],9,Bracket.fact (5,7,9) true⟩,
   .extreme 9 1 true ⟨(2,5,7),[],1,Bracket.fact (5,7,1) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .extreme 2 8 true ⟨(5,7,9),[],8,Bracket.fact (5,7,8) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),1,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,3,4),[7],6,Bracket.fact (4,2,6) false⟩ true (588734586933/1000000000000) .box,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .capacity ⟨(0,3,4),[6,7],5,Bracket.fact (4,0,5) false⟩ true (164235394949/200000000000) .box,
   .capacity ⟨(0,3,5),[6],7,Bracket.fact (3,5,7) false⟩ true (110458272537/200000000000) .box,
   .mesh (0,1,3,7,5,6) true,
   .mesh (0,3,9,7,6,5) false]

def tableRootppppmmmmpp : List SFact := conclusions (initial ++ pathRootppppmmmmpp) traceRootppppmmmmpp

theorem signsRootppppmmmmpp_checked :
    replaySigns inputRootppppmmmmpp (initial ++ pathRootppppmmmmpp) traceRootppppmmmmpp = some tableRootppppmmmmpp := by decide +kernel

theorem signsRootppppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpp) : AllHold (SFact.Holds V) tableRootppppmmmmpp :=
  S.stage_signs hp (inputRootppppmmmmpp_sound S hp) signsRootppppmmmmpp_checked

def seedsRootppppmmmmpp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6,7],(823/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(287217/1000000)⟩ 0,(287217/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9119568507/50000000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,4) true [6,7],(347/500)),
   (.cost (0,3,5) true [6],(279/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,7) true [6],(279/1000)),
   (.cost (0,3,9) true [5,6,7],(823/1000)),
   (.cost (0,4,5) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(93481/1000000)⟩ 2,(93481/1000000)),
   (.ancestor ⟨136,true,(156447/500000)⟩ 3,(156447/500000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(101217/1000000)⟩ 5,(101217/1000000)),
   (.ancestor ⟨157,true,(60129/500000)⟩ 6,(60129/500000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨169,true,(99089/1000000)⟩ 7,(99089/1000000)),
   (.ancestor ⟨237,true,(61599/500000)⟩ 8,(61599/500000)),
   (.ancestor ⟨245,true,(284959/1000000)⟩ 9,(284959/1000000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,7) false [],(93/1000)),
   (.ancestor ⟨249,true,(190833/500000)⟩ 10,(190833/500000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.ancestor ⟨459,true,(138573/1000000)⟩ 11,(138573/1000000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.ancestor ⟨469,true,(97833/500000)⟩ 12,(97833/500000)),
   (.ancestor ⟨479,true,(24703/200000)⟩ 13,(24703/200000)),
   (.ancestor ⟨579,true,(154483/1000000)⟩ 14,(154483/1000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,3,4) true .box,(164235394949/200000000000)),
   (.cap (0,3,9) true .box,(19078515359/20000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 15,(153/500)),
   (.cap (2,3,4) true .box,(588734586933/1000000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000))]

def ancestorsRootppppmmmmpp : Array Endpoint := #[
   ⟨16,true,(287217/1000000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨126,true,(93481/1000000)⟩,
   ⟨136,true,(156447/500000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(101217/1000000)⟩,
   ⟨157,true,(60129/500000)⟩,
   ⟨169,true,(99089/1000000)⟩,
   ⟨237,true,(61599/500000)⟩,
   ⟨245,true,(284959/1000000)⟩,
   ⟨249,true,(190833/500000)⟩,
   ⟨459,true,(138573/1000000)⟩,
   ⟨469,true,(97833/500000)⟩,
   ⟨479,true,(24703/200000)⟩,
   ⟨579,true,(154483/1000000)⟩,
   ⟨134,false,(153/500)⟩]

theorem seedsRootppppmmmmpp_checked :
    (seedsRootppppmmmmpp.all (fun (b,v) => b.check inputRootppppmmmmpp tableRootppppmmmmpp ancestorsRootppppmmmmpp v)) = true := by decide +kernel

private theorem ancestorRootppppmmmmppValue0 :
    recordAt recordsRootppppmmmmp 1 = (⟨16,true,(287217/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue1 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue2 :
    recordAt recordsRootppppmmmmp 13 = (⟨126,true,(93481/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue3 :
    recordAt recordsRootppppmmmmp 109 = (⟨136,true,(156447/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue5 :
    recordAt recordsRootppppmmmmp 22 = (⟨156,true,(101217/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue6 :
    recordAt recordsRootppppmmmmp 121 = (⟨157,true,(60129/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue7 :
    recordAt recordsRootppppmmmmp 65 = (⟨169,true,(99089/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue8 :
    recordAt recordsRootppppmmmmp 28 = (⟨237,true,(61599/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue9 :
    recordAt recordsRootppppmmmmp 132 = (⟨245,true,(284959/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue10 :
    recordAt recordsRootppppmmmmp 138 = (⟨249,true,(190833/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue11 :
    recordAt recordsRootppppmmmmp 134 = (⟨459,true,(138573/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue12 :
    recordAt recordsRootppppmmmmp 137 = (⟨469,true,(97833/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue13 :
    recordAt recordsRootppppmmmmp 140 = (⟨479,true,(24703/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue14 :
    recordAt recordsRootppppmmmmp 127 = (⟨579,true,(154483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmppValue15 :
    recordAt recordsRootppppmmmmp 52 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpp) : RecordsHold A ancestorsRootppppmmmmpp := by
  intro i hi
  have h : i < 16 := hi
  interval_cases i
  · change (⟨16,true,(287217/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue0 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 1)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 141)
  · change (⟨126,true,(93481/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue2 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 13)
  · change (⟨136,true,(156447/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue3 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 109)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(101217/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue5 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 22)
  · change (⟨157,true,(60129/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue6 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 121)
  · change (⟨169,true,(99089/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue7 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 65)
  · change (⟨237,true,(61599/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue8 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 28)
  · change (⟨245,true,(284959/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue9 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 132)
  · change (⟨249,true,(190833/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue10 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 138)
  · change (⟨459,true,(138573/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue11 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 134)
  · change (⟨469,true,(97833/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue12 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 137)
  · change (⟨479,true,(24703/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue13 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 140)
  · change (⟨579,true,(154483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue14 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 127)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmppValue15 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpp) (by decide +kernel) hp)) 52)

def stepsRootppppmmmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [44,8,1],⟨135,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [44,9,2],⟨136,false,(499543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [44,20,10],⟨17,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 5)) [46,8,14],⟨359,false,(290963/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [39,12,14],⟨49,true,(324573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [36,20,24],⟨135,true,(153129/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [38,36,43],⟨359,true,(340483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,9⟩)) [7,3,55,0,46],⟨14,true,(86921/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,9⟩)) [8,3,0,14,46],⟨15,true,(26859/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,5⟩)) [16,59,17,0,51],⟨12,true,(14879/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [47,53,20,60,0],⟨127,false,(15911/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,7⟩)) [52,53,20,2,0],⟨167,false,(8617/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,25,17,21,51],⟨129,true,(149127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [27,18,33,16,61],⟨236,true,(149383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [64,63,34,16,50],⟨126,true,(101343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [35,0,21,7,46],⟨134,true,(33537/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,9⟩)) [20,11,21,10,44],⟨379,true,(125119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,4,7,9⟩)) [35,10,67,7,46],⟨347,true,(59113/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,7⟩)) [30,7,68,5,49],⟨47,true,(96831/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [33,2,65,15,62],⟨26,true,(131049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 1 3 4 6 7)) [40,0,37,58,68,2,53],⟨346,true,(140647/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 9)) [31,0,22,4,63,7,46],⟨124,true,(455557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [34,0,26,4,63,9,46],⟨126,true,(2843/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 9)) [8,63,14,16,11,17,54],⟨12,true,(62787/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [40,74,15,72,69,73,61],⟨46,true,(183807/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [75,20,40,0,15,66,52],⟨47,true,(43731/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 7)) [28,20,32,66,30,56,47],⟨457,true,(28919/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [7,25,35,59,55,56,46],⟨145,true,(182337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 7)) [0,30,20,5,10,72,49],⟨17,true,(411997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 7)) [0,30,20,5,10,72,53],⟨234,true,(477699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [56,30,36,72,20,28,49],⟨157,true,(82677/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 5 7 9)) [36,31,67,28,57,30,49],⟨579,true,(87317/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [0,33,20,70,10,73,53],⟨236,true,(237227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 9)) [0,34,21,70,3,83,46],⟨126,true,(29969/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 7)) [53,50,20,6,10,63,0],⟨279,false,(435627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 4 6 7)) [40,6,15,31,76,34,85],⟨46,true,(208187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [66,34,71,63,19,31,50],⟨146,true,(25821/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 7)) [0,40,20,86,10,87,53],⟨346,true,(75593/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [0,41,21,86,3,88,46],⟨146,true,(112261/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [0,42,21,76,3,68,46],⟨147,true,(3641/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 5)) [56,55,8,22,59,35,44],⟨459,true,(153839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 4)) [0,40,66,15,58,37,45],⟨167,true,(151573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [35,15,55,37,11,40,45],⟨679,true,(140497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,4))) [48,7,44],⟨14,false,(6147/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,44,59],⟨135,false,(123331/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [20,44,79],⟨37,false,(374763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [78,12,59],⟨14,true,(382773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [23,59,13],⟨16,true,(301653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [33,70,15],⟨27,true,(317049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,9))) [91,12,14],⟨49,true,(339839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [33,84,92],⟨127,true,(364449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [36,20,81],⟨135,true,(175677/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [37,20,92],⟨136,true,(337573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [33,34,93],⟨279,true,(326497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [68,36,77],⟨345,true,(163451/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [67,36,82],⟨359,true,(392753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [67,37,93],⟨369,true,(44827/125000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,9,1) [5,6,7] true)) [44],⟨139,true,(71109/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,3,7) true) [99,96],⟨23,true,(100451/500000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [32,85],⟨259,true,(2503/15625)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,5) true) [105,95],⟨134,true,(169259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [97],⟨12,true,(382773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [111],⟨123,false,(830741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [80],⟨124,false,(522301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [72],⟨234,false,(544443/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,3,4,false⟩) [44,102,8,59,7,111],⟨345,true,(330843/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,4,9,false⟩) [44,102,8,59,100,22,35],⟨459,true,(191581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,1,false⟩) [44,103,9,98,44],⟨16,false,(449187/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,4,false⟩) [44,20,10,79,97,45],⟨47,false,(352559/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,9,false⟩) [44,20,10,79,3,46],⟨79,false,(521073/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,3,false⟩) [44,20,10,79,109,16],⟨237,true,(241327/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,9,false⟩) [44,20,10,79,6,63,50],⟨279,false,(203761/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,4,false⟩) [44,20,10,79,7,111],⟨347,true,(397/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,9,false⟩) [44,20,10,79,11,108],⟨379,true,(132101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,3,false⟩) [94,78,12,59,0,7],⟨35,true,(153631/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,6,false⟩) [94,78,12,59,98,86],⟨56,true,(10253/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,7,false⟩) [94,78,12,59,79,76],⟨57,true,(25137/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,7,true⟩) [118,23,126,59,76,90,40],⟨457,true,(133329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,5,true⟩) [96,37,15,9,125,127],⟨56,true,(53719/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,4,5,false⟩) [96,37,15,9,12,116,128],⟨456,true,(16203/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,0,1,true⟩) [46,106,14,125,0,3],⟨15,true,(110191/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [113,83,103,84,22,31,35],⟨469,true,(210299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [113,121,20,101,22,31,35],⟨479,true,(25063/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,4,false⟩) [114,29,89,84,114],⟨146,false,(12377/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,4,true⟩) [114,29,89,84,48,115],⟨346,false,(377029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),7,0,1,true⟩) [115,123,30,121,112,0,97],⟨17,true,(457971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [50,107,34,83,17,102,25],⟨156,true,(60523/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,5,true⟩) [122,93,34,33,32,110],⟨256,true,(100227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,6),7,0,5,true⟩) [135,40,37,123,125,12,129],⟨57,true,(30143/200000)⟩⟩,
   ⟨.ordinary (.relation (.mesh (0,1,3,7,5,6) true 0)) [131],⟨13,true,(840613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.mesh (0,3,9,7,6,5) false 2)) [124],⟨39,true,(862523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [44,125,131],⟨135,false,(462307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [44,20,136],⟨37,false,(328789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [53,131,139],⟨157,false,(123427/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [143,9,15],⟨367,false,(142789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [143,37,15],⟨36,false,(142789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [117,12,14],⟨49,true,(377581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [120,139,14],⟨579,false,(138679/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [121,101,20],⟨123,true,(87347/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [29,138,130],⟨245,true,(355257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [29,34,132],⟨249,true,(396299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,9⟩)) [7,3,147,140,46],⟨14,true,(400389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [9,136,140,15,143],⟨16,true,(22957/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,9⟩)) [111,3,22,140,94],⟨139,true,(190983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [149,25,17,154,142],⟨129,true,(44747/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,9⟩)) [101,22,155,90,114],⟨179,true,(57401/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,5,7,9⟩)) [101,25,17,156,144],⟨129,true,(180553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,9⟩)) [154,137,103,25,142],⟨169,true,(117913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [83,157,34,149,50],⟨126,true,(25171/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,9⟩)) [151,17,150,157,114],⟨259,true,(48343/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,9⟩)) [20,141,154,10,44],⟨379,true,(2371/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,4,7,9⟩)) [35,10,161,7,46],⟨347,true,(137597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,4,6⟩)) [162,15,40,10,119],⟨367,true,(27473/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,4,6⟩)) [162,15,40,10,145],⟨47,true,(135667/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,4,9⟩)) [161,164,133,10,120],⟨347,true,(73057/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,5,7⟩)) [104,25,160,156,148],⟨129,true,(37903/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 1 3 4 6 7)) [40,140,163,152,165,153,135],⟨17,true,(466399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 6)) [29,140,159,7,114,146,134],⟨23,true,(18369/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 9)) [151,140,22,168,166,7,46],⟨124,true,(515753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [34,140,158,168,166,9,46],⟨126,true,(68379/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 4 6)) [169,15,29,167,170,164,134],⟨27,true,(83023/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 4 9)) [151,167,22,171,166,164,120],⟨124,true,(52749/100000)⟩⟩]

def recordsRootppppmmmmpp : Array Endpoint := recordsThrough seedsRootppppmmmmpp stepsRootppppmmmmpp 122

theorem recordsRootppppmmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpp) : RecordsHold A recordsRootppppmmmmpp := by
  have hsigns := signsRootppppmmmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmmmpp_sound S hp) (ancestorsRootppppmmmmpp_sound S hp) seedsRootppppmmmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmmmpp stepsRootppppmmmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmmmpp stepsRootppppmmmmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmmmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmmmpp stepsRootppppmmmmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmmmpp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmmmpp stepsRootppppmmmmpp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmmmpp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmmmpp stepsRootppppmmmmpp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppppmmmmpp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmmmpp stepsRootppppmmmmpp 122) :=
    S.run_area hsigns h4 (ss := (stepsRootppppmmmmpp.drop 120).take 2) (by decide +kernel)
  exact h5

def endRootppppmmmmpp : ScalarEnd := .interval 172 114

theorem terminalRootppppmmmmpp_checked : endRootppppmmmmpp.check tableRootppppmmmmpp recordsRootppppmmmmpp = true := by decide +kernel

theorem caseRootppppmmmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmmmpp) : False :=
  S.scalar_end (signsRootppppmmmmpp_sound S hp) (recordsRootppppmmmmpp_sound S hp) terminalRootppppmmmmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
