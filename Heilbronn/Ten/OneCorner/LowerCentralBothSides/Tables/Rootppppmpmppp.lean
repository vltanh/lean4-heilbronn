module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmpmpp

/-! Exact signed and affine deductions for rootppppmpmppp. -/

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

def pathRootppppmpmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) true]

def inputRootppppmpmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(109297/200000)),((33081/250000),(599997/1000000)),((323941/1000000),(171459/200000)),((37733/200000),(718627/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppp) : inputRootppppmpmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmpmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmppp) (by decide +kernel) hp))) (boxRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmpmppp : List SignStep := [
   .box (0,6,9) true (707477743/12500000000),
   .box (0,7,9) true (11597223463/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (7134693507/200000000000),
   .box (3,5,9) false (-319383849/50000000000),
   .box (4,5,8) true (19256728629/1000000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),1,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,1,4,5,6⟩ (Bracket.fact (7,4,5) true)]

def tableRootppppmpmppp : List SFact := conclusions (initial ++ pathRootppppmpmppp) traceRootppppmpmppp

theorem signsRootppppmpmppp_checked :
    replaySigns inputRootppppmpmppp (initial ++ pathRootppppmpmppp) traceRootppppmpmppp = some tableRootppppmpmppp := by decide +kernel

theorem signsRootppppmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppp) : AllHold (SFact.Holds V) tableRootppppmpmppp :=
  S.stage_signs hp (inputRootppppmpmppp_sound S hp) signsRootppppmpmppp_checked

def seedsRootppppmpmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(284991/1000000)⟩ 0,(284991/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 1,(78889/500000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,4) true [6,7],(347/500)),
   (.cost (0,3,5) true [6],(279/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,7) true [6],(279/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 2,(148193/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(98991/1000000)⟩ 4,(98991/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [6],(279/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨368,true,(100829/1000000)⟩ 5,(100829/1000000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 6,(12089/15625)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.ancestor ⟨37,false,(675179/1000000)⟩ 7,(675179/1000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (3,4,6) true .box,(13487095751/25000000000))]

def ancestorsRootppppmpmppp : Array Endpoint := #[
   ⟨16,true,(284991/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨135,true,(148193/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(98991/1000000)⟩,
   ⟨368,true,(100829/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨37,false,(675179/1000000)⟩]

theorem seedsRootppppmpmppp_checked :
    (seedsRootppppmpmppp.all (fun (b,v) => b.check inputRootppppmpmppp tableRootppppmpmppp ancestorsRootppppmpmppp v)) = true := by decide +kernel

private theorem ancestorRootppppmpmpppValue0 :
    recordAt recordsRootppppmpmpp 32 = (⟨16,true,(284991/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmpppValue1 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmpppValue2 :
    recordAt recordsGlobalFinal 128 = (⟨135,true,(148193/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmpppValue3 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmpppValue4 :
    recordAt recordsRootppppmpmpp 13 = (⟨156,true,(98991/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmpppValue5 :
    recordAt recordsRootppppmpmpp 20 = (⟨368,true,(100829/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmpppValue6 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmpppValue7 :
    recordAt recordsRootppppmpmpp 23 = (⟨37,false,(675179/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppp) : RecordsHold A ancestorsRootppppmpmppp := by
  intro i hi
  have h : i < 8 := hi
  interval_cases i
  · change (⟨16,true,(284991/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmpppValue0 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppp) (by decide +kernel) hp)) 32)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmpppValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmppp) (by decide +kernel) hp)) 144)
  · change (⟨135,true,(148193/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmpppValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmppp) (by decide +kernel) hp)) 128)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmpppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmppp) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(98991/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmpppValue4 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppp) (by decide +kernel) hp)) 13)
  · change (⟨368,true,(100829/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmpppValue5 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppp) (by decide +kernel) hp)) 20)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmpppValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmppp) (by decide +kernel) hp)) 120)
  · change (⟨37,false,(675179/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmpppValue7 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppp) (by decide +kernel) hp)) 23)

def stepsRootppppmpmppp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [5,2,8,0,37],⟨25,true,(52579/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [7,13,9,11,40],⟨46,true,(54201/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [29,45,34,7,43],⟨47,true,(138323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,44,2],⟨12,true,(145579/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [29,39,46],⟨37,false,(19683/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,2,false⟩) [37,17,8,2,47,5],⟨25,true,(54507/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,3,4,true⟩) [37,17,8,2,39,42],⟨345,false,(690223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,0,1,false⟩) [39,28,45,9,37,38],⟨16,false,(583287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,4,true⟩) [48,31,13,9,7,46],⟨46,true,(61447/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,6),7,0,4,true⟩) [43,34,31,29,7,52],⟨47,true,(140821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [15,49,2],⟨12,true,(147507/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [39,29,53],⟨37,false,(313679/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [5,2,8,54,37],⟨25,true,(110237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [7,13,9,53,55],⟨46,true,(61877/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [29,57,34,7,43],⟨47,true,(14097/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [1,35,19,58,4,29,41],⟨147,true,(3753/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,56,2],⟨12,true,(296237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [29,39,58],⟨37,false,(627209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [29,18,59],⟨134,true,(11193/40000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [62],⟨123,false,(28807/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,2,false⟩) [37,17,8,2,60,5],⟨25,true,(177/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,4,false⟩) [51,21,12,2,7,62,28],⟨345,true,(174781/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,4,true⟩) [61,31,13,9,7,58],⟨46,true,(24761/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,6),7,0,4,true⟩) [43,34,31,29,7,66],⟨47,true,(70489/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [15,64,2],⟨12,true,(2373/8000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [39,29,67],⟨37,false,(627201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [5,2,8,68,37],⟨25,true,(27687/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [7,13,9,67,69],⟨46,true,(3869/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [29,71,34,7,43],⟨47,true,(140979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 6)) [65,16,30,14,28,15,63],⟨456,true,(65031/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [1,35,19,72,4,29,41],⟨147,true,(46913/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,70,2],⟨12,true,(74187/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [29,39,72],⟨37,false,(392/625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [29,18,74],⟨134,true,(139913/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [77],⟨123,false,(360087/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,2,false⟩) [37,17,8,2,75,5],⟨25,true,(110787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,7,true⟩) [51,21,12,2,72,74,34],⟨457,true,(50637/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,4,true⟩) [76,31,13,9,7,72],⟨46,true,(123809/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [42,29,74,18,21,30,73],⟨567,true,(24893/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [15,79,2],⟨12,true,(296787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [24,25,82],⟨257,true,(71393/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [5,2,8,83,37],⟨25,true,(110799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,85,2],⟨12,true,(296799/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,2,false⟩) [37,17,8,2,86,5],⟨25,true,(110803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [15,87,2],⟨12,true,(296803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [5,2,8,88,37],⟨25,true,(27701/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,89,2],⟨12,true,(74201/250000)⟩⟩]

def recordsRootppppmpmppp : Array Endpoint := recordsThrough seedsRootppppmpmppp stepsRootppppmpmppp 47

theorem recordsRootppppmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppp) : RecordsHold A recordsRootppppmpmppp := by
  have hsigns := signsRootppppmpmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmpmppp_sound S hp) (ancestorsRootppppmpmppp_sound S hp) seedsRootppppmpmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmpmppp stepsRootppppmpmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmpmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmpmppp stepsRootppppmpmppp 47) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmpmppp.drop 24).take 23) (by decide +kernel)
  exact h1

def factorsRootppppmpmppp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,36,15,2,89,90,0,0⟩,[((8508690683/12500000000),[0,1]),((-9671190683/12500000000),[0,4]),((-9671190683/12500000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,4),6,0,1,false⟩,39,28,81,9,0,37,38⟩,[((502246087427/1562500000000),[]),((123809/1000000),[0]),((93/1000),[0,3]),((-26911829/31250000),[0,6])]⟩,
   ⟨.endpoint (1,2,3) true 78,[((360087/500000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,1,6) false 51,[((583287/1000000),[]),((-1),[0,6])]⟩,
   ⟨.endpoint (2,3,8) false 23,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) true 27,[((-279/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 84,[((-71393/250000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,6) false 24,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) false 25,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 26,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 29,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,6) true 28,[((721/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 33,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 30,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 32,[((-100829/1000000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 35,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) true 80,[((-50637/500000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (4,6,7) true 34,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,5) false 15,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 18,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,9) true 20,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,5,9) true 22,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,5,6) true 21,[((-98991/1000000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,4) true 7,[((153/500),[]),((-1),[2,3])]⟩,
   ⟨.endpoint (0,3,7) true 10,[((-279/1000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 8,[((-279/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 9,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 3,[((-284991/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,6,7) true 13,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,8,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,3,4,5) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,3]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,8) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,5,6) [7] true (.standard 0),(3,4,6),(3,4,5),(3,5,6),true,true,true,(2697/5000),28,50⟩,[((237250783/1000000000),[]),((-429823/1000000),[2,3]),((-651/2500),[2,4]),((690223/1000000),[2,6]),((279/1000),[3,5]),((150823/1000000),[3,7]),((-279/1000),[4]),((2697/5000),[4,7]),((651/2500),[5]),((-2697/5000),[5,6]),((-150823/1000000),[6]),((-690223/1000000),[7])]⟩]

def polynomialsRootppppmpmppp : List Polynomial := factorsRootppppmpmppp.map PhysicalFactor.polynomial

theorem factorsRootppppmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppp) : ∀ p ∈ polynomialsRootppppmpmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmpmppp_sound S hp) (signsRootppppmpmppp_sound S hp) (recordsRootppppmpmppp_sound S hp)
  decide +kernel

def midRootppppmpmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(109297/200000)),((33081/250000),(599997/1000000)),((323941/1000000),(171459/200000)),((37733/200000),(718627/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmpmppp : Box := [((347/500),(870061/1000000)),((104617/250000),(426881/500000)),((93/250),(74487/100000)),((41081/100000),(822581/1000000)),((106889/1000000),(108523/250000)),((318753/1000000),(599997/1000000)),((5118/15625),(149639/200000)),((214849/1000000),(283361/500000)),((477403/1000000),(857179/1000000)),((127747/250000),(86261/100000)),((356243/500000),1),((27231/250000),(287339/500000)),((106889/1000000),(227731/500000)),((846821/1000000),1)]

def cutsRootppppmpmppp : List Cut := [
   ⟨24,2,false,(819989/1000000)⟩,
   ⟨24,3,false,(822581/1000000)⟩,
   ⟨28,0,true,(347/500)⟩,
   ⟨4,1,false,(27181/31250)⟩,
   ⟨2,2,false,(189137/250000)⟩,
   ⟨20,0,false,(87027/100000)⟩,
   ⟨20,3,true,(409631/1000000)⟩,
   ⟨20,13,true,(423191/500000)⟩,
   ⟨30,4,true,(106863/1000000)⟩,
   ⟨14,11,false,(303703/500000)⟩,
   ⟨31,6,true,(163737/500000)⟩,
   ⟨3,6,false,(105059/125000)⟩,
   ⟨5,8,true,(210349/500000)⟩,
   ⟨13,7,false,(624459/1000000)⟩,
   ⟨19,9,true,(127747/250000)⟩,
   ⟨8,6,false,(3863/5000)⟩,
   ⟨17,8,true,(212759/500000)⟩,
   ⟨26,5,true,(318753/1000000)⟩,
   ⟨27,7,true,(10741/50000)⟩,
   ⟨6,4,false,(133519/250000)⟩,
   ⟨36,11,false,(302929/500000)⟩,
   ⟨38,4,false,(457457/1000000)⟩,
   ⟨41,7,false,(286169/500000)⟩,
   ⟨40,11,false,(575239/1000000)⟩,
   ⟨0,4,false,(55833/125000)⟩,
   ⟨1,6,false,(192607/250000)⟩,
   ⟨23,11,true,(53461/500000)⟩,
   ⟨24,2,false,(373507/500000)⟩,
   ⟨29,12,true,(106863/1000000)⟩,
   ⟨4,1,false,(854709/1000000)⟩,
   ⟨20,0,false,(870061/1000000)⟩,
   ⟨20,3,true,(12837/31250)⟩,
   ⟨20,13,true,(846811/1000000)⟩,
   ⟨30,4,true,(106889/1000000)⟩,
   ⟨18,4,false,(108673/250000)⟩,
   ⟨31,6,true,(5118/15625)⟩,
   ⟨8,6,false,(93567/125000)⟩,
   ⟨17,8,true,(473999/1000000)⟩,
   ⟨27,7,true,(214849/1000000)⟩,
   ⟨41,7,false,(283361/500000)⟩,
   ⟨40,11,false,(57469/100000)⟩,
   ⟨23,11,true,(13601/125000)⟩,
   ⟨24,2,false,(372459/500000)⟩,
   ⟨29,12,true,(106889/1000000)⟩,
   ⟨4,1,false,(853799/1000000)⟩,
   ⟨20,3,true,(41081/100000)⟩,
   ⟨20,13,true,(846821/1000000)⟩,
   ⟨18,4,false,(86823/200000)⟩,
   ⟨8,6,false,(46763/62500)⟩,
   ⟨17,8,true,(477403/1000000)⟩,
   ⟨40,11,false,(287339/500000)⟩,
   ⟨23,11,true,(27231/250000)⟩,
   ⟨24,2,false,(74487/100000)⟩,
   ⟨4,1,false,(426881/500000)⟩,
   ⟨18,4,false,(108523/250000)⟩,
   ⟨8,6,false,(149639/200000)⟩]

theorem midRootppppmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppp) : midRootppppmpmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmpmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmpmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppp) : boxRootppppmpmppp.Holds x := by
  have hb := midRootppppmpmppp_sound S hp
  have hf := factorsRootppppmpmppp_sound S hp
  have b0 : Box.Holds [((347/500),(870061/1000000)),((104617/250000),(854709/1000000)),((93/250),(373507/500000)),((12837/31250),(822581/1000000)),((106863/1000000),(55833/125000)),((318753/1000000),(599997/1000000)),((163737/500000),(192607/250000)),((10741/50000),(286169/500000)),((212759/500000),(857179/1000000)),((127747/250000),(86261/100000)),((356243/500000),1),((53461/500000),(575239/1000000)),((106863/1000000),(227731/500000)),((423191/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmpmppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(870061/1000000)),((104617/250000),(426881/500000)),((93/250),(74487/100000)),((41081/100000),(822581/1000000)),((106889/1000000),(108523/250000)),((318753/1000000),(599997/1000000)),((5118/15625),(149639/200000)),((214849/1000000),(283361/500000)),((477403/1000000),(857179/1000000)),((127747/250000),(86261/100000)),((356243/500000),1),((27231/250000),(287339/500000)),((106889/1000000),(227731/500000)),((846821/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmpmppp.drop 32).take 24) (by decide +kernel)
  exact b1

def combinationRootppppmpmppp : Combination := ⟨[.coordinate 10 false,.coordinate 0 true,.coordinate 7 false,.coordinate 2 true,.coordinate 8 false,.coordinate 13 false,.coordinate 3 true,.coordinate 4 true,.coordinate 0 false,.coordinate 6 false,.physical 33,.coordinate 6 true,.coordinate 7 true,.coordinate 3 false,.physical 34,.coordinate 11 true,.coordinate 9 false,.coordinate 13 true,.coordinate 1 false,.coordinate 2 false,.coordinate 1 true,.coordinate 5 true,.coordinate 8 true,.coordinate 12 true,.physical 35,.coordinate 5 false,.coordinate 4 false,.coordinate 9 true,.coordinate 11 false,.coordinate 10 true,.physical 23,.coordinate 12 false,.physical 24,.physical 29,.physical 4,.physical 20,.physical 21,.physical 30,.physical 18,.physical 11,.physical 12,.physical 10,.physical 15,.physical 32,.physical 9,.physical 13,.physical 19,.physical 8,.physical 17,.physical 26,.physical 27,.physical 25,.physical 22,.physical 7,.physical 16,.physical 37,.physical 39,.physical 40],
   [(5,[0,0]),
    (86,[1,1,2]),
    (25,[1,3,4]),
    (602,[1,3,5]),
    (701,[1,5,6]),
    (5625,[1,7,8]),
    (2513,[1,7,9]),
    (20,[0,1,7]),
    (108,[1,7,10]),
    (38,[1,5,11]),
    (727,[1,10,11]),
    (189,[1,12,13]),
    (86,[1,12,14]),
    (97,[1,15,16]),
    (9,[0,1,17]),
    (1155,[1,4,8]),
    (595,[1,4,18]),
    (4,[0,1,18]),
    (78,[0,1,19]),
    (5407,[1,4,13]),
    (2086,[1,2,5]),
    (234,[0,1,4]),
    (1222,[3,4,20]),
    (158,[3,5,20]),
    (2073,[5,7,20]),
    (294,[2,20,21]),
    (10,[0,20,21]),
    (703,[10,20,21]),
    (485,[5,11,20]),
    (90,[0,12,20]),
    (816,[16,16,20]),
    (108,[3,3,9]),
    (1299,[0,3,3]),
    (5881,[3,4,6]),
    (114,[3,5,6]),
    (2815,[3,7,9]),
    (6,[0,3,7]),
    (1123,[3,5,7]),
    (1064,[3,7,10]),
    (40,[0,3,11]),
    (531,[3,10,11]),
    (313,[3,9,12]),
    (110,[0,3,22]),
    (34,[3,13,15]),
    (552,[3,4,15]),
    (798,[0,3,15]),
    (4,[0,3,23]),
    (5,[0,3,17]),
    (292,[2,3,4]),
    (35,[0,0,3]),
    (78,[0,3,14]),
    (56,[2,6,6]),
    (944,[5,6,11]),
    (727,[6,11,24]),
    (312,[5,6,23]),
    (326,[6,10,16]),
    (6,[5,6,14]),
    (2815,[2,7,7]),
    (695,[2,7,21]),
    (3471,[5,7,21]),
    (104,[2,7,12]),
    (1148,[7,12,14]),
    (1002,[2,7,23]),
    (182,[5,7,23]),
    (3621,[5,7,8]),
    (1087,[7,14,19]),
    (2815,[7,9,25]),
    (2516,[7,14,25]),
    (1343,[5,7,9]),
    (30,[2,5,7]),
    (546,[7,10,16]),
    (16,[0,5,7]),
    (2558,[5,5,7]),
    (1558,[5,11,21]),
    (10000,[8,21,23]),
    (16,[0,21,23]),
    (2558,[5,21,23]),
    (2932,[10,17,21]),
    (2341,[8,10,21]),
    (364,[5,18,21]),
    (1324,[2,10,21]),
    (116,[10,16,21]),
    (2022,[5,11,23]),
    (2824,[2,5,11]),
    (18,[0,5,11]),
    (2176,[5,5,11]),
    (2002,[5,11,24]),
    (2735,[5,12,22]),
    (1164,[12,19,23]),
    (1148,[12,13,23]),
    (341,[12,23,26]),
    (2824,[2,12,23]),
    (18,[0,12,23]),
    (2176,[5,12,23]),
    (868,[12,14,23]),
    (2741,[2,10,12]),
    (3,[0,10,12]),
    (2086,[5,12,14]),
    (11,[5,15,22]),
    (165,[10,22,24]),
    (633,[18,27,27]),
    (832,[15,18,27]),
    (199,[4,15,27]),
    (97,[14,15,27]),
    (50,[14,18,27]),
    (199,[0,16,27]),
    (25,[0,27,28]),
    (499,[10,10,27]),
    (6,[10,16,29]),
    (539,[15,15,18]),
    (394,[4,15,15]),
    (116,[4,10,15]),
    (238,[4,14,15]),
    (369,[0,15,16]),
    (34,[10,15,16]),
    (3249,[8,23,23]),
    (2022,[10,17,23]),
    (3597,[8,8,23]),
    (16,[0,8,23]),
    (3579,[5,8,23]),
    (3387,[8,10,23]),
    (305,[2,10,23]),
    (8,[0,23,28]),
    (90,[10,17,19]),
    (8,[0,10,17]),
    (1021,[5,10,17]),
    (314,[10,17,24]),
    (849,[10,10,17]),
    (1221,[5,8,18]),
    (865,[4,8,10]),
    (108,[8,10,10]),
    (1155,[5,5,18]),
    (643,[9,10,19]),
    (1831,[10,16,19]),
    (17,[0,10,19]),
    (602,[5,14,19]),
    (364,[5,9,14]),
    (2626,[2,10,16]),
    (435,[2,10,24]),
    (1992,[2,10,10]),
    (22,[10,16,16]),
    (9,[10,16,24]),
    (8,[0,0,5]),
    (9,[0,5,14]),
    (404,[3,30]),
    (27,[29,30]),
    (135,[15,30]),
    (6,[17,30]),
    (149,[16,30]),
    (4,[30,31]),
    (1382,[1,32]),
    (383,[7,32]),
    (99,[11,32]),
    (123,[12,32]),
    (1039,[27,32]),
    (483,[10,32]),
    (732,[23,33]),
    (204,[10,33]),
    (1111,[27,34]),
    (404,[15,34]),
    (27,[0,34]),
    (2341,[21,35]),
    (2334,[23,35]),
    (279,[19,35]),
    (849,[16,35]),
    (1021,[5,35]),
    (108,[10,35]),
    (1895,[36]),
    (2516,[20,36]),
    (279,[3,36]),
    (3471,[21,36]),
    (808,[12,36]),
    (849,[27,36]),
    (182,[23,36]),
    (3597,[8,36]),
    (1786,[9,36]),
    (16,[0,36]),
    (2558,[5,36]),
    (1726,[7,37]),
    (505,[2,37]),
    (167,[16,37]),
    (461,[38]),
    (2516,[7,38]),
    (231,[21,38]),
    (2582,[17,38]),
    (2028,[8,38]),
    (727,[9,38]),
    (165,[2,38]),
    (849,[16,38]),
    (4,[0,38]),
    (182,[31,38]),
    (108,[10,38]),
    (994,[3,39]),
    (1724,[27,39]),
    (591,[25,39]),
    (82,[14,39]),
    (1299,[3,40]),
    (199,[27,40]),
    (394,[15,40]),
    (11,[17,40]),
    (122,[18,40]),
    (116,[13,40]),
    (6207,[41]),
    (2338,[3,41]),
    (1223,[6,41]),
    (199,[27,41]),
    (11,[17,41]),
    (1185,[8,41]),
    (1141,[18,41]),
    (787,[26,41]),
    (2016,[2,41]),
    (125,[0,41]),
    (34,[28,41]),
    (849,[21,42]),
    (1103,[1,43]),
    (787,[7,43]),
    (2824,[2,43]),
    (382,[16,43]),
    (113,[0,43]),
    (132,[14,43]),
    (3238,[44]),
    (512,[1,44]),
    (6,[20,44]),
    (443,[7,44]),
    (720,[21,44]),
    (2735,[27,44]),
    (2022,[23,44]),
    (2824,[2,44]),
    (18,[0,44]),
    (2176,[5,44]),
    (1164,[24,44]),
    (842,[10,44]),
    (2080,[45]),
    (1492,[20,45]),
    (104,[3,45]),
    (2815,[7,45]),
    (695,[21,45]),
    (104,[12,45]),
    (733,[22,45]),
    (1786,[23,45]),
    (82,[8,45]),
    (6,[0,45]),
    (838,[5,45]),
    (354,[10,45]),
    (733,[11,46]),
    (238,[15,46]),
    (1991,[8,46]),
    (1625,[18,46]),
    (4377,[13,46]),
    (1520,[26,46]),
    (234,[0,46]),
    (3755,[47]),
    (2048,[6,47]),
    (546,[7,47]),
    (2735,[17,47]),
    (370,[18,47]),
    (733,[25,47]),
    (5566,[2,47]),
    (205,[16,47]),
    (116,[0,47]),
    (729,[24,47]),
    (178,[14,47]),
    (1080,[48]),
    (2048,[6,48]),
    (177,[27,48]),
    (328,[8,48]),
    (417,[18,48]),
    (2453,[19,48]),
    (241,[26,48]),
    (733,[25,48]),
    (2741,[2,48]),
    (3,[0,48]),
    (423,[23,49]),
    (306,[10,49]),
    (990,[3,50]),
    (2420,[23,50]),
    (1203,[13,50]),
    (209,[2,50]),
    (45,[0,50]),
    (2936,[10,50]),
    (1039,[3,51]),
    (81,[15,51]),
    (781,[14,51]),
    (733,[4,52]),
    (82,[8,53]),
    (6,[0,53]),
    (594,[10,53]),
    (849,[5,54]),
    (591,[21,55]),
    (1786,[11,55]),
    (740,[10,55]),
    (4,[23,56]),
    (6,[5,56]),
    (11,[16,57]),
    (8,[0,57])]⟩

theorem terminalRootppppmpmppp_checked : combinationRootppppmpmppp.check polynomialsRootppppmpmppp boxRootppppmpmppp = true := by decide +kernel

theorem caseRootppppmpmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmpmppp) : False :=
  Combination.false_of_check (boxRootppppmpmppp_sound S hp) (factorsRootppppmpmppp_sound S hp) terminalRootppppmpmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
