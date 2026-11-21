module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmp

/-! Exact signed and affine deductions for rootpppmmmpmpp. -/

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

def pathRootpppmmmpmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true,Bracket.fact (1,6,7) false,Bracket.fact (4,5,7) true,Bracket.fact (0,3,5) true]

def inputRootpppmmmpmpp : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((27661/62500),(874923/1000000)),((46647/125000),(212451/250000)),((174173/1000000),(578843/1000000)),((106291/1000000),(235147/500000)),((486531/1000000),(171459/200000)),((256613/1000000),(173097/250000)),((56493/200000),(318509/500000)),((320199/1000000),(11036/15625)),((356243/500000),1),((106291/1000000),(121523/250000)),((106291/1000000),(144963/500000)),((417837/500000),1)]

theorem inputRootpppmmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpp) : inputRootpppmmmpmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmpp) (by decide +kernel) hp))) (boxRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmpmpp : List SignStep := [
   .box (0,5,9) true (-4600694679/500000000000),
   .box (0,6,9) true (-102920011803/500000000000),
   .box (0,7,8) false (40756024471/500000000000),
   .box (0,7,9) true (-15636381453/500000000000),
   .box (1,3,5) false (-8344410439/1000000000000),
   .box (1,4,5) false (-20756909573/200000000000),
   .box (2,3,5) true (78504158313/1000000000000),
   .box (3,5,9) false (-35196037081/250000000000),
   .box (4,5,8) true (4071906043/1000000000000),
   .extreme 3 4 true ⟨(0,5,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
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
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (2413912557/3906250000) .box,
   .capacity ⟨(2,3,5),[6],7,Bracket.fact (3,5,7) false⟩ true (83990656861/125000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,1,3) false),
   .plucker ⟨7,0,1,3,9⟩ (Bracket.fact (7,3,9) true),
   .capacity ⟨(0,3,7),[5],6,Bracket.fact (0,3,6) false⟩ true (7266147127/12500000000) .box]

def tableRootpppmmmpmpp : List SFact := conclusions (initial ++ pathRootpppmmmpmpp) traceRootpppmmmpmpp

theorem signsRootpppmmmpmpp_checked :
    replaySigns inputRootpppmmmpmpp (initial ++ pathRootpppmmmpmpp) traceRootpppmmmpmpp = some tableRootpppmmmpmpp := by decide +kernel

theorem signsRootpppmmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpp) : AllHold (SFact.Holds V) tableRootpppmmmpmpp :=
  S.stage_signs hp (inputRootpppmmmpmpp_sound S hp) signsRootpppmmmpmpp_checked

def seedsRootpppmmmpmpp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.ancestor ⟨17,true,(187409/1000000)⟩ 0,(187409/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨26,true,(18771/125000)⟩ 1,(18771/125000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.cost (0,3,4) true [5,7],(347/500)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,3,9) true [5,7],(347/500)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,6) false [5,7],(347/500)),
   (.ancestor ⟨47,true,(1633/15625)⟩ 3,(1633/15625)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 4,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.cost (0,6,9) true [5,7],(347/500)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(299851/1000000)⟩ 5,(299851/1000000)),
   (.ancestor ⟨127,true,(113851/1000000)⟩ 6,(113851/1000000)),
   (.ancestor ⟨135,true,(75361/200000)⟩ 7,(75361/200000)),
   (.ancestor ⟨136,true,(159911/1000000)⟩ 8,(159911/1000000)),
   (.ancestor ⟨137,true,(154709/1000000)⟩ 9,(154709/1000000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 10,(60101/500000)),
   (.ancestor ⟨146,true,(40863/250000)⟩ 11,(40863/250000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(39387/125000)⟩ 12,(39387/125000)),
   (.ancestor ⟨157,true,(16137/125000)⟩ 13,(16137/125000)),
   (.ancestor ⟨159,true,(96943/1000000)⟩ 14,(96943/1000000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.ancestor ⟨179,true,(97503/1000000)⟩ 15,(97503/1000000)),
   (.ancestor ⟨235,true,(317873/1000000)⟩ 16,(317873/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨379,true,(108617/500000)⟩ 17,(108617/500000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cap (0,1,3) false .box,(874923/1000000)),
   (.cap (0,1,6) false .box,(150013422657/200000000000)),
   (.cap (0,2,3) true .box,(765490255929/1000000000000)),
   (.cap (0,2,4) true .box,(874923/1000000)),
   (.cap (0,3,4) true .box,(6522197333/7812500000)),
   (.cap (0,3,9) true .box,(59559884649/62500000000)),
   (.ancestor ⟨46,false,(93761/125000)⟩ 18,(93761/125000)),
   (.ancestor ⟨69,false,(207429/250000)⟩ 19,(207429/250000)),
   (.ancestor ⟨134,false,(153/500)⟩ 20,(153/500)),
   (.ancestor ⟨136,false,(95867/200000)⟩ 21,(95867/200000)),
   (.ancestor ⟨237,false,(268443/500000)⟩ 22,(268443/500000)),
   (.cap (2,3,9) true .box,(854662837371/1000000000000)),
   (.ancestor ⟨269,false,(4659/8000)⟩ 23,(4659/8000))]

def ancestorsRootpppmmmpmpp : Array Endpoint := #[
   ⟨17,true,(187409/1000000)⟩,
   ⟨26,true,(18771/125000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨47,true,(1633/15625)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨126,true,(299851/1000000)⟩,
   ⟨127,true,(113851/1000000)⟩,
   ⟨135,true,(75361/200000)⟩,
   ⟨136,true,(159911/1000000)⟩,
   ⟨137,true,(154709/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨146,true,(40863/250000)⟩,
   ⟨156,true,(39387/125000)⟩,
   ⟨157,true,(16137/125000)⟩,
   ⟨159,true,(96943/1000000)⟩,
   ⟨179,true,(97503/1000000)⟩,
   ⟨235,true,(317873/1000000)⟩,
   ⟨379,true,(108617/500000)⟩,
   ⟨46,false,(93761/125000)⟩,
   ⟨69,false,(207429/250000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨136,false,(95867/200000)⟩,
   ⟨237,false,(268443/500000)⟩,
   ⟨269,false,(4659/8000)⟩]

theorem seedsRootpppmmmpmpp_checked :
    (seedsRootpppmmmpmpp.all (fun (b,v) => b.check inputRootpppmmmpmpp tableRootpppmmmpmpp ancestorsRootpppmmmpmpp v)) = true := by decide +kernel

private theorem ancestorRootpppmmmpmppValue0 :
    recordAt recordsRootpppmmmpmp 195 = (⟨17,true,(187409/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue1 :
    recordAt recordsRootpppmmmpmp 232 = (⟨26,true,(18771/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue3 :
    recordAt recordsRootpppmmmpmp 230 = (⟨47,true,(1633/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue4 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue5 :
    recordAt recordsRootpppmmmpmp 78 = (⟨126,true,(299851/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue6 :
    recordAt recordsRootpppmmmpmp 74 = (⟨127,true,(113851/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue7 :
    recordAt recordsRootpppmmmpmp 231 = (⟨135,true,(75361/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue8 :
    recordAt recordsRootpppmmmpmp 236 = (⟨136,true,(159911/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue9 :
    recordAt recordsRootpppmmmpmp 229 = (⟨137,true,(154709/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue10 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue11 :
    recordAt recordsRootpppmmmpmp 220 = (⟨146,true,(40863/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue12 :
    recordAt recordsRootpppmmmpmp 225 = (⟨156,true,(39387/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue13 :
    recordAt recordsRootpppmmmpmp 222 = (⟨157,true,(16137/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue14 :
    recordAt recordsRootpppmmmpmp 210 = (⟨159,true,(96943/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue15 :
    recordAt recordsRootpppmmmpmp 170 = (⟨179,true,(97503/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue16 :
    recordAt recordsRootpppmmmpmp 226 = (⟨235,true,(317873/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue17 :
    recordAt recordsRootpppmmmpmp 239 = (⟨379,true,(108617/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue18 :
    recordAt recordsRootpppmmmpmp 91 = (⟨46,false,(93761/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue19 :
    recordAt recordsRootpppmmmpmp 212 = (⟨69,false,(207429/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue20 :
    recordAt recordsRootpppmmmpmp 61 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue21 :
    recordAt recordsRootpppmmmpmp 92 = (⟨136,false,(95867/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue22 :
    recordAt recordsRootpppmmmpmp 238 = (⟨237,false,(268443/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmppValue23 :
    recordAt recordsRootpppmmmpmp 221 = (⟨269,false,(4659/8000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpp) : RecordsHold A ancestorsRootpppmmmpmpp := by
  intro i hi
  have h : i < 24 := hi
  interval_cases i
  · change (⟨17,true,(187409/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue0 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 195)
  · change (⟨26,true,(18771/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue1 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 232)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 141)
  · change (⟨47,true,(1633/15625)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue3 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 230)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 123)
  · change (⟨126,true,(299851/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue5 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 78)
  · change (⟨127,true,(113851/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue6 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 74)
  · change (⟨135,true,(75361/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue7 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 231)
  · change (⟨136,true,(159911/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue8 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 236)
  · change (⟨137,true,(154709/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue9 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 229)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 137)
  · change (⟨146,true,(40863/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue11 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 220)
  · change (⟨156,true,(39387/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue12 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 225)
  · change (⟨157,true,(16137/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue13 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 222)
  · change (⟨159,true,(96943/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue14 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 210)
  · change (⟨179,true,(97503/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue15 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 170)
  · change (⟨235,true,(317873/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue16 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 226)
  · change (⟨379,true,(108617/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue17 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 239)
  · change (⟨46,false,(93761/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue18 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 91)
  · change (⟨69,false,(207429/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue19 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 212)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue20 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 61)
  · change (⟨136,false,(95867/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue21 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 92)
  · change (⟨237,false,(268443/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue22 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 238)
  · change (⟨269,false,(4659/8000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmppValue23 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpp) (by decide +kernel) hp)) 221)

def stepsRootpppmmmpmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [46,9,1],⟨135,false,(688923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [46,11,3],⟨137,false,(204257/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [46,27,3],⟨37,false,(106561/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [47,1,17],⟨156,false,(141017/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [47,31,17],⟨15,false,(85493/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [47,34,19],⟨17,false,(94517/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [47,34,3],⟨67,false,(469659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [37,5,10],⟨23,true,(42021/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [61,9,18],⟨357,false,(69361/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,6) 5)) [52,13,17],⟨456,false,(70511/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,9⟩)) [8,4,16,0,51],⟨14,true,(40269/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,6,7⟩)) [52,64,69,19,2],⟨47,false,(327679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,6,9⟩)) [16,2,14,4,53],⟨14,true,(57813/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,17,14,18,65],⟨45,true,(79059/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,9⟩)) [28,2,26,4,46],⟨169,true,(112343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,4⟩)) [21,8,54,48,46],⟨234,true,(282763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [37,0,21,10,48],⟨136,true,(168629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [41,0,28,8,51],⟨134,true,(77633/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,6⟩)) [74,10,37,8,48],⟨346,true,(118667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [38,10,37,12,48],⟨369,true,(168629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,9⟩)) [41,71,30,8,54],⟨49,true,(70301/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,9⟩)) [41,14,77,79,50],⟨469,true,(117281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,3,7⟩)) [25,18,32,9,63],⟨357,true,(6879/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [36,18,39,9,67],⟨25,true,(5509/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,3⟩)) [37,2,23,10,55],⟨26,true,(7713/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,4,7⟩)) [29,19,34,14,47],⟨467,true,(146847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,4,9⟩)) [80,2,73,14,53],⟨146,true,(3001/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,7,9⟩)) [34,20,73,19,47],⟨679,true,(31959/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,6⟩)) [24,19,34,6,64],⟨267,true,(19081/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,4,5,6⟩)) [45,19,84,18,70],⟨567,true,(120861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [38,4,28,7,51],⟨129,true,(115011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,3,4,6⟩)) [41,20,78,79,51],⟨469,true,(7343/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [40,0,35,66,89,11,51],⟨127,true,(27159/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [21,18,27,82,91,9,56],⟨15,true,(175487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 9)) [40,2,35,83,89,19,53],⟨127,true,(139121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [72,27,45,0,18,76,59],⟨47,true,(150153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 4 6 9)) [14,33,90,92,79,31,53],⟨145,true,(106363/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 3 4 7)) [8,34,94,75,11,85,47],⟨347,true,(95623/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 3 4 9)) [8,73,41,2,79,75,51],⟨146,true,(99651/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 7)) [72,34,45,2,18,97,62],⟨47,true,(173351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 5 6)) [36,34,42,93,37,32,60],⟨256,true,(5337/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [75,40,43,89,34,38,58],⟨137,true,(3903/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 0 1 6 7)) [2,45,34,72,19,95,68],⟨17,true,(245701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 4 6)) [71,88,97,18,2,45,52],⟨157,true,(148017/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 4 6 9)) [90,18,20,45,79,88,52],⟨579,true,(72961/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [9,46,92],⟨135,false,(151609/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [81,9,18],⟨37,true,(16179/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [18,17,88],⟨67,true,(306861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [87,93,34],⟨126,true,(384769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [102,34,88],⟨156,true,(180939/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [37,99,42],⟨235,true,(12777/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [40,87,86],⟨269,true,(93371/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [96,81,45],⟨345,true,(210913/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [44,81,103],⟨359,true,(7824/15625)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,5) true) [111,104],⟨134,true,(85883/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [113],⟨123,false,(414117/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,3,true⟩) [47,34,106,101,46,10],⟨37,false,(224689/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [47,34,106,101,8,113,77],⟨347,true,(8469/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,6,true⟩) [47,34,106,101,14,97],⟨467,true,(33517/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,6,false⟩) [50,111,72,9,10,14],⟨56,true,(23731/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,2,4,true⟩) [50,111,72,9,49,74],⟨245,false,(279097/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,3,4,true⟩) [50,116,98,105,50],⟨347,false,(337911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [115,81,18,9,48,56],⟨235,false,(6997/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,3,4,true⟩) [115,81,18,9,50,120],⟨345,false,(139807/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,0,1,true⟩) [52,117,106,98,71,2],⟨17,true,(254993/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,0,6,true⟩) [52,117,106,98,52],⟨67,false,(6393/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,1,true⟩) [124,88,18,118,2,123],⟨15,true,(27113/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,4,true⟩) [124,88,18,118,14,98],⟨45,true,(197963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [114,37,75,107,22,109],⟨256,true,(39709/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [121,42,127,37,38,112],⟨369,true,(6203/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,5,true⟩) [121,42,127,37,119,122],⟨456,false,(93229/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,4,false⟩) [57,128,110,37,49,50,79],⟨46,false,(182901/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,0,1,true⟩) [129,88,117,45,71,125,2],⟨17,true,(9869/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,0,4,true⟩) [129,88,117,45,126,14],⟨47,true,(209629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [100,105,131],⟨13,true,(198877/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [47,108,118],⟨15,false,(146633/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [34,131,106],⟨16,true,(715669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [47,34,131],⟨67,false,(17063/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [116,105,132],⟨34,true,(372467/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,9⟩)) [137,4,79,133,51],⟨14,true,(307441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [9,135,10,125,46],⟨56,true,(99127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [9,131,133,18,134],⟨37,true,(176209/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [140,135,10,131,46],⟨67,true,(321839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,6,7⟩)) [132,135,138,141,130],⟨17,true,(340309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [142,139,135,18,136],⟨15,true,(73471/250000)⟩⟩]

def recordsRootpppmmmpmpp : Array Endpoint := recordsThrough seedsRootpppmmmpmpp stepsRootpppmmmpmpp 85

theorem recordsRootpppmmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpp) : RecordsHold A recordsRootpppmmmpmpp := by
  have hsigns := signsRootpppmmmpmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmpmpp_sound S hp) (ancestorsRootpppmmmpmpp_sound S hp) seedsRootpppmmmpmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmpmpp stepsRootpppmmmpmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmmpmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmpmpp stepsRootpppmmmpmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpppmmmpmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmmpmpp stepsRootpppmmmpmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpppmmmpmpp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmmpmpp stepsRootpppmmmpmpp 85) :=
    S.run_area hsigns h2 (ss := (stepsRootpppmmmpmpp.drop 72).take 13) (by decide +kernel)
  exact h3

def endRootpppmmmpmpp : ScalarEnd := .interval 143 134

theorem terminalRootpppmmmpmpp_checked : endRootpppmmmpmpp.check tableRootpppmmmpmpp recordsRootpppmmmpmpp = true := by decide +kernel

theorem caseRootpppmmmpmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpp) : False :=
  S.scalar_end (signsRootpppmmmpmpp_sound S hp) (recordsRootpppmmmpmpp_sound S hp) terminalRootpppmmmpmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
