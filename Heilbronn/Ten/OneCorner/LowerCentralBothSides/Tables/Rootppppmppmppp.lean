module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmpp

/-! Exact signed and affine deductions for rootppppmppmppp. -/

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

def pathRootppppmppmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) true]

def inputRootppppmppmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppp) : inputRootppppmppmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp))) (boxRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmppp : List SignStep := [
   .box (0,6,9) true (-8780217649/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 2 8 true ⟨(6,7,9),[],8,Bracket.fact (6,7,8) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,1,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmppp : List SFact := conclusions (initial ++ pathRootppppmppmppp) traceRootppppmppmppp

theorem signsRootppppmppmppp_checked :
    replaySigns inputRootppppmppmppp (initial ++ pathRootppppmppmppp) traceRootppppmppmppp = some tableRootppppmppmppp := by decide +kernel

theorem signsRootppppmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppp) : AllHold (SFact.Holds V) tableRootppppmppmppp :=
  S.stage_signs hp (inputRootppppmppmppp_sound S hp) signsRootppppmppmppp_checked

def seedsRootppppmppmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(51433/500000)⟩ 2,(51433/500000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 3,(148193/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 5,(121673/1000000)),
   (.ancestor ⟨146,true,(142911/500000)⟩ 6,(142911/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 7,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.ancestor ⟨179,true,(12059/125000)⟩ 8,(12059/125000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 9,(121583/1000000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨357,true,(131193/1000000)⟩ 10,(131193/1000000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 11,(113207/1000000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(1257/12500)⟩ 12,(1257/12500)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨578,true,(24297/200000)⟩ 13,(24297/200000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,3,5) true .box,(7008411/12500000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 14,(721/1000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,7,9) true .box,(3862298591/10000000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 15,(674361/1000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,5,8) false .box,(109424222409/200000000000)),
   (.ancestor ⟨278,false,(570741/1000000)⟩ 16,(570741/1000000)),
   (.cap (3,4,5) true .box,(22245274657/31250000000)),
   (.cap (4,5,8) true .box,(79651584479/100000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmppmppp : Array Endpoint := #[
   ⟨23,true,(78889/500000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨126,true,(51433/500000)⟩,
   ⟨135,true,(148193/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨145,true,(121673/1000000)⟩,
   ⟨146,true,(142911/500000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨179,true,(12059/125000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨357,true,(131193/1000000)⟩,
   ⟨358,true,(113207/1000000)⟩,
   ⟨378,true,(1257/12500)⟩,
   ⟨578,true,(24297/200000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨235,false,(674361/1000000)⟩,
   ⟨278,false,(570741/1000000)⟩]

theorem seedsRootppppmppmppp_checked :
    (seedsRootppppmppmppp.all (fun (b,v) => b.check inputRootppppmppmppp tableRootppppmppmppp ancestorsRootppppmppmppp v)) = true := by decide +kernel

private theorem ancestorRootppppmppmpppValue0 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue1 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue2 :
    recordAt recordsRootppppmppmpp 37 = (⟨126,true,(51433/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue3 :
    recordAt recordsGlobalFinal 128 = (⟨135,true,(148193/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue5 :
    recordAt recordsGlobalFinal 133 = (⟨145,true,(121673/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue6 :
    recordAt recordsRootppppmppmpp 40 = (⟨146,true,(142911/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue7 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue8 :
    recordAt recordsRootppppmppmpp 9 = (⟨179,true,(12059/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue9 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue10 :
    recordAt recordsRootppppmppmpp 15 = (⟨357,true,(131193/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue11 :
    recordAt recordsGlobalFinal 142 = (⟨358,true,(113207/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue12 :
    recordAt recordsRootppppmppmpp 16 = (⟨378,true,(1257/12500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue13 :
    recordAt recordsRootppppmppmpp 22 = (⟨578,true,(24297/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue14 :
    recordAt recordsRootppppmppmpp 27 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue15 :
    recordAt recordsRootppppmppmpp 28 = (⟨235,false,(674361/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmpppValue16 :
    recordAt recordsRootppppmppmpp 36 = (⟨278,false,(570741/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppp) : RecordsHold A ancestorsRootppppmppmppp := by
  intro i hi
  have h : i < 17 := hi
  interval_cases i
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 144)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 124)
  · change (⟨126,true,(51433/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue2 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 37)
  · change (⟨135,true,(148193/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 128)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 137)
  · change (⟨145,true,(121673/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 133)
  · change (⟨146,true,(142911/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue6 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 40)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 131)
  · change (⟨179,true,(12059/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue8 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 9)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 134)
  · change (⟨357,true,(131193/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue10 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 15)
  · change (⟨358,true,(113207/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 142)
  · change (⟨378,true,(1257/12500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue12 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 16)
  · change (⟨578,true,(24297/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue13 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 22)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue14 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 27)
  · change (⟨235,false,(674361/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue15 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 28)
  · change (⟨278,false,(570741/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmpppValue16 ▸ (S.area_record (recordsRootppppmppmpp_sound S (scope_sound (earlier := pathRootppppmppmpp) (later := pathRootppppmppmppp) (by decide +kernel) hp)) 36)

def stepsRootppppmppmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [45,43,47],⟨458,true,(61497/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 4)) [29,26,16,35,12,41,52],⟨468,true,(803/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [53,35,26,14,18,31,42],⟨367,true,(116523/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,8,false⟩) [55,37,22,18,24,40,67],⟨578,true,(72303/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,6,8,false⟩) [55,37,22,18,26,41,68],⟨678,true,(753/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,1,9,true⟩) [63,71,35,34,15,27,28],⟨169,true,(98223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,1,true⟩) [64,43,39,37,1,2,3],⟨17,true,(33809/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [64,43,39,37,19,23,25],⟨179,true,(96553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,0,3,true⟩) [65,70,45,43,50,51,9],⟨37,false,(707227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,8,true⟩) [65,70,45,43,61,62],⟨278,false,(265459/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [66,48,46,45,20,24,25],⟨157,true,(807/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [66,48,46,45,21,26,72],⟨167,true,(59439/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [44,22,78],⟨146,true,(152439/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,34,69],⟨237,true,(302523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [34,35,71],⟨278,true,(2241/8000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [45,43,70],⟨458,true,(165303/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [80,1,18,5,52],⟨37,true,(241979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [81,23,48,12,36,22,57],⟨279,true,(103413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,34,18,7,73,30,75],⟨126,true,(103917/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [49,13,6,3,83,18,80],⟨357,true,(34023/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [53,35,26,85,18,80,42],⟨367,true,(119381/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,7,9,false⟩) [53,35,26,85,74,84,48],⟨679,true,(9469/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,8,false⟩) [55,37,22,18,24,40,82],⟨578,true,(29627/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,1,9,true⟩) [76,71,35,34,15,74,28],⟨169,true,(98629/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,1,true⟩) [64,43,86,37,1,2,3],⟨17,true,(169761/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,3,true⟩) [65,89,45,43,59,60,32],⟨237,false,(8983/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [66,48,46,45,79,26,90],⟨167,true,(121421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [44,22,93],⟨146,true,(307421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,34,87],⟨237,true,(305381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [45,43,89],⟨458,true,(66827/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [46,44,88],⟨469,true,(28069/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [95,1,18,5,52],⟨37,true,(30509/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,34,18,7,91,30,75],⟨126,true,(104011/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [49,13,6,3,98,18,95],⟨357,true,(136687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [53,35,26,99,18,95,42],⟨367,true,(7483/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,8,false⟩) [55,37,22,18,24,40,96],⟨578,true,(74337/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [92,101,34,30,13,17,77],⟨156,true,(51601/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,1,true⟩) [64,43,100,37,1,2,3],⟨17,true,(21231/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [66,48,46,45,94,26,90],⟨167,true,(121753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [44,22,105],⟨146,true,(307753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,34,101],⟨237,true,(4777/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [45,43,102],⟨458,true,(167337/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [107,1,18,5,52],⟨37,true,(244327/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,34,18,7,104,30,75],⟨126,true,(52011/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [49,13,6,3,109,18,107],⟨357,true,(3419/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [53,35,26,110,18,107,42],⟨367,true,(11977/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,8,false⟩) [55,37,22,18,24,40,108],⟨578,true,(37189/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,1,true⟩) [64,43,111,37,1,2,3],⟨17,true,(169859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [66,48,46,45,106,26,90],⟨167,true,(121797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [44,22,115],⟨146,true,(307797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,34,112],⟨237,true,(30577/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [45,43,113],⟨458,true,(83689/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [117,1,18,5,52],⟨37,true,(244357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,34,18,7,114,30,75],⟨126,true,(13003/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [49,13,6,3,119,18,117],⟨357,true,(2137/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [53,35,26,120,18,117,42],⟨367,true,(4791/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,8,false⟩) [55,37,22,18,24,40,118],⟨578,true,(148769/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,1,true⟩) [64,43,121,37,1,2,3],⟨17,true,(8493/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,3,true⟩) [65,123,45,43,59,60,32],⟨237,false,(57487/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [66,48,46,45,116,26,90],⟨167,true,(60901/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [44,22,126],⟨146,true,(153901/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,34,122],⟨237,true,(12231/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [45,43,123],⟨458,true,(334769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [128,1,18,5,52],⟨37,true,(244361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,122,5,126,1,34,52],⟨67,true,(70567/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [49,13,6,3,130,18,128],⟨357,true,(13677/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,8,false⟩) [55,37,22,18,24,40,129],⟨578,true,(148771/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [66,48,46,45,127,26,90],⟨167,true,(121803/1000000)⟩⟩]

def recordsRootppppmppmppp : Array Endpoint := recordsThrough seedsRootppppmppmppp stepsRootppppmppmppp 68

theorem recordsRootppppmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppp) : RecordsHold A recordsRootppppmppmppp := by
  have hsigns := signsRootppppmppmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmppp_sound S hp) (ancestorsRootppppmppmppp_sound S hp) seedsRootppppmppmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmppp stepsRootppppmppmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmppp stepsRootppppmppmppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmppp stepsRootppppmppmppp 68) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmppmppp.drop 48).take 20) (by decide +kernel)
  exact h2

def factorsRootppppmppmppp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,125,122,34,30,0,1,124⟩,[((-457084767/10000000000),[]),((-93/1000),[0]),((-4791/40000),[0,1]),((57487/100000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,5),7,0,1,true⟩,64,43,132,37,1,2,3⟩,[((-1130760230601/31250000000000),[]),((-93/1000),[0]),((-13677/100000),[0,3]),((-93/1000),[0,4]),((22245274657/31250000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(4,5,8),7,1,9,true⟩,65,133,45,43,23,25,28⟩,[((-4294227056547/100000000000000),[]),((148771/1000000),[0,3]),((93/1000),[0,4]),((-79651584479/100000000000),[0,8]),((93/1000),[0,10]),((46174484479/100000000000),[0,12]),((-148771/1000000),[3,13]),((-93/1000),[4,13]),((93/1000),[5,12]),((79651584479/100000000000),[8,13]),((-79651584479/100000000000),[9,12]),((-93/1000),[10,13]),((93/1000),[11,12]),((148771/1000000),[12])]⟩,
   ⟨.endpoint (2,3,8) false 32,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 30,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,5,6) false 33,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) true 34,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 35,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,7) true 37,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,5,6) true 38,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 41,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 45,[((-93/1000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (4,7,9) false 46,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) true 43,[((-93/1000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (4,6,7) false 44,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 97,[((-28069/100000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 11,[((-390831989883/1000000000000),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,5) false 13,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 18,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,7) false 22,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 23,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 74,[((-96553/1000000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,7) true 77,[((-807/8000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,5,9) true 25,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,5,6) true 103,[((-51601/500000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) true 134,[((-121803/1000000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) true 26,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) false 10,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 131,[((-70567/500000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (7,8,9) false 48,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (1,2,6,7,9) true false (.original (.scalar 54)),[((367506923331/1000000000000),[0,8]),((-367506923331/1000000000000),[0,12]),((1023/1000),[1,9]),((-1023/1000),[1,13]),((655493076669/1000000000000),[8,13]),((-655493076669/1000000000000),[9,12])]⟩,
   ⟨.pentagon (1,2,6,7,9) true true (.original (.scalar 58)),[((-3862298591/10000000000),[0,1]),((1023/1000),[0,8]),((-6367701409/10000000000),[0,12]),((1023/1000),[1,9]),((-6367701409/10000000000),[1,13])]⟩,
   ⟨.pentagon (1,6,8,3,4) true true (.original (.scalar 55)),[((1023/1000),[0]),((-5172897921/12500000000),[0,3]),((-7614602079/12500000000),[0,6]),((1023/1000),[2,6]),((5172897921/12500000000),[3,7]),((-5172897921/12500000000),[6]),((-1023/1000),[7])]⟩,
   ⟨.pentagon (1,6,8,3,9) true true (.original (.scalar 56)),[((1023/1000),[0]),((-271470765393/500000000000),[0,6]),((-240029234607/500000000000),[0,12]),((1023/1000),[2,6]),((-240029234607/500000000000),[6,13]),((-1023/1000),[7]),((240029234607/500000000000),[7,12])]⟩,
   ⟨.pentagon (1,6,8,7,9) true true (.original (.scalar 58)),[((-3862298591/10000000000),[0,6]),((1023/1000),[0,8]),((-6367701409/10000000000),[0,12]),((1023/1000),[6,9]),((-6367701409/10000000000),[6,13]),((-1023/1000),[7,8]),((6367701409/10000000000),[7,12])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,4,5) [6,7] false) true,[((-93/125),[]),((-1),[1,5]),(1,[1,11]),(1,[3,5]),((-1),[3,11]),((-1),[4]),(1,[10])]⟩,
   ⟨.relation (.quad (3,4,9,8) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.relation (.quad (4,9,6,8) [7] false) true,[((-449/1000),[]),((-1),[3,11]),(1,[3,13]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10]),((-1),[12])]⟩]

def polynomialsRootppppmppmppp : List Polynomial := factorsRootppppmppmppp.map PhysicalFactor.polynomial

theorem factorsRootppppmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppp) : ∀ p ∈ polynomialsRootppppmppmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmppp_sound S hp) (signsRootppppmppmppp_sound S hp) (recordsRootppppmppmppp_sound S hp)
  decide +kernel

def midRootppppmppmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(499669/1000000)),((33081/250000),(599997/1000000)),((191829/500000),(171459/200000)),((37733/200000),(25489/40000)),((136967/500000),(196553/250000)),((49839/100000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppmppp : List Cut := [
   ⟨15,7,false,(25489/40000)⟩,
   ⟨14,8,false,(786871/1000000)⟩,
   ⟨44,4,false,(499669/1000000)⟩,
   ⟨0,6,true,(23919/62500)⟩,
   ⟨1,8,true,(136967/500000)⟩,
   ⟨18,9,true,(498291/1000000)⟩,
   ⟨14,8,false,(98293/125000)⟩,
   ⟨0,6,true,(191829/500000)⟩,
   ⟨18,9,true,(498373/1000000)⟩,
   ⟨14,8,false,(157247/200000)⟩,
   ⟨18,9,true,(49839/100000)⟩,
   ⟨14,8,false,(196553/250000)⟩]

theorem midRootppppmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppp) : midRootppppmppmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppp) : boxRootppppmppmppp.Holds x := by
  have hb := midRootppppmppmppp_sound S hp
  have hf := factorsRootppppmppmppp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(499669/1000000)),((33081/250000),(599997/1000000)),((191829/500000),(171459/200000)),((37733/200000),(25489/40000)),((136967/500000),(196553/250000)),((49839/100000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmppp.drop 0).take 12) (by decide +kernel)
  exact b0

def combinationRootppppmppmppp : Combination := ⟨[.coordinate 10 false,.coordinate 13 false,.physical 34,.coordinate 0 true,.coordinate 2 true,.coordinate 3 true,.coordinate 4 true,.coordinate 0 false,.coordinate 6 false,.coordinate 8 true,.coordinate 9 true,.coordinate 5 false,.coordinate 12 false,.coordinate 1 true,.coordinate 7 true,.physical 35,.coordinate 9 false,.physical 33,.coordinate 6 true,.coordinate 12 true,.coordinate 11 false,.coordinate 7 false,.coordinate 5 true,.coordinate 11 true,.coordinate 13 true,.coordinate 1 false,.coordinate 3 false,.coordinate 8 false,.coordinate 2 false,.coordinate 4 false,.physical 27,.physical 28,.physical 3,.physical 16,.physical 20,.physical 23,.coordinate 10 true,.physical 29,.physical 17,.physical 7,.physical 10,.physical 15,.physical 4,.physical 8,.physical 12,.physical 21,.physical 19,.physical 31,.physical 9,.physical 32,.physical 18,.physical 6,.physical 14,.physical 13,.physical 26,.physical 24,.physical 22,.physical 5,.physical 25,.physical 11,.physical 30,.physical 41,.physical 42,.physical 43,.physical 45,.physical 46,.physical 2,.physical 36,.physical 37,.physical 38,.physical 39,.physical 40],
   [(1927,[0,1]),
    (474,[0,2]),
    (894,[0,3,4]),
    (2059,[1,3,5]),
    (960,[2,3,5]),
    (420,[3,6,7]),
    (4715,[3,6,8]),
    (943,[1,3,9]),
    (111,[0,3,10]),
    (121,[0,3,11]),
    (221,[0,3,12]),
    (1968,[0,1,3]),
    (90,[8,13,13]),
    (842,[13,14,15]),
    (304,[1,8,13]),
    (530,[0,1,13]),
    (773,[13,15,15]),
    (684,[2,4,5]),
    (280,[4,6,16]),
    (966,[1,4,6]),
    (1399,[4,6,17]),
    (17,[4,11,18]),
    (98,[4,15,18]),
    (158,[0,4,14]),
    (1890,[0,4,9]),
    (185,[1,4,9]),
    (504,[4,7,19]),
    (3472,[0,4,19]),
    (153,[4,19,20]),
    (59,[0,4,11]),
    (3765,[0,4,8]),
    (1115,[4,17,21]),
    (153,[0,1,4]),
    (293,[0,4,15]),
    (794,[0,4,17]),
    (1524,[1,5,6]),
    (100,[5,17,22]),
    (3707,[5,11,14]),
    (4720,[1,5,14]),
    (1148,[5,14,15]),
    (1213,[1,5,9]),
    (1391,[1,5,19]),
    (1112,[1,5,8]),
    (332,[1,5,16]),
    (412,[0,1,5]),
    (1709,[1,1,5]),
    (316,[6,6,7]),
    (2021,[6,6,16]),
    (554,[1,6,22]),
    (2021,[6,17,22]),
    (627,[2,6,22]),
    (29,[6,8,23]),
    (180,[6,16,23]),
    (1533,[6,7,19]),
    (5232,[6,19,21]),
    (921,[6,16,19]),
    (6,[1,6,19]),
    (919,[6,17,24]),
    (2297,[2,6,24]),
    (5348,[6,7,16]),
    (1244,[1,6,7]),
    (672,[6,7,15]),
    (476,[6,7,17]),
    (2498,[6,16,25]),
    (1088,[6,16,26]),
    (5232,[1,6,8]),
    (488,[6,8,15]),
    (2194,[6,16,21]),
    (29,[0,6,21]),
    (2402,[6,17,21]),
    (921,[1,6,27]),
    (67,[22,22,25]),
    (347,[14,17,22]),
    (645,[2,9,22]),
    (180,[17,22,23]),
    (1205,[19,21,22]),
    (59,[19,20,22]),
    (1093,[17,19,22]),
    (6560,[16,22,26]),
    (100,[17,22,27]),
    (3193,[16,17,22]),
    (59,[0,1,22]),
    (884,[2,17,22]),
    (1714,[0,1,18]),
    (90,[2,2,18]),
    (99,[2,9,14]),
    (1512,[12,14,23]),
    (50,[7,14,19]),
    (31,[14,16,19]),
    (273,[14,16,25]),
    (1512,[0,1,14]),
    (2417,[1,9,19]),
    (1010,[0,1,9]),
    (1010,[0,10,19]),
    (1749,[10,17,19]),
    (6291,[10,17,24]),
    (1051,[0,10,15]),
    (744,[0,2,10]),
    (603,[10,15,17]),
    (955,[2,10,17]),
    (1968,[7,19,23]),
    (679,[19,23,25]),
    (2272,[8,19,23]),
    (902,[2,23,25]),
    (1446,[16,23,26]),
    (296,[8,15,23]),
    (197,[8,17,23]),
    (1227,[16,17,23]),
    (2362,[7,19,19]),
    (2417,[19,19,20]),
    (965,[17,19,24]),
    (965,[2,19,24]),
    (4740,[7,8,19]),
    (1406,[0,7,19]),
    (2639,[16,19,25]),
    (1562,[17,19,28]),
    (143,[0,11,19]),
    (559,[0,19,21]),
    (744,[1,19,21]),
    (2817,[17,19,21]),
    (1051,[2,19,21]),
    (3613,[15,19,27]),
    (159,[2,16,19]),
    (2417,[0,1,19]),
    (2005,[17,19,20]),
    (510,[2,15,19]),
    (371,[17,24,26]),
    (6291,[17,21,24]),
    (2034,[17,24,27]),
    (815,[17,17,24]),
    (1630,[2,17,24]),
    (815,[2,2,24]),
    (456,[7,7,25]),
    (815,[1,7,7]),
    (3316,[0,7,8]),
    (434,[2,7,8]),
    (183,[0,7,17]),
    (635,[7,15,17]),
    (86,[2,7,17]),
    (102,[8,11,28]),
    (446,[8,15,28]),
    (279,[8,17,28]),
    (874,[17,27,28]),
    (214,[0,2,28]),
    (932,[17,17,28]),
    (124,[0,11,26]),
    (667,[0,16,26]),
    (143,[0,1,29]),
    (6988,[8,11,16]),
    (79,[8,11,15]),
    (152,[8,11,17]),
    (59,[0,11,16]),
    (126,[1,8,16]),
    (1217,[8,15,16]),
    (751,[8,16,17]),
    (652,[2,8,16]),
    (744,[1,1,8]),
    (229,[8,15,15]),
    (3678,[8,15,17]),
    (2646,[16,17,21]),
    (296,[0,15,21]),
    (3283,[17,20,21]),
    (2308,[2,17,21]),
    (5862,[15,17,27]),
    (231,[0,16,17]),
    (709,[0,12,15]),
    (296,[0,2,15]),
    (304,[17,17,20]),
    (221,[2,30]),
    (2157,[22,31]),
    (1292,[10,31]),
    (4845,[7,31]),
    (5710,[18,32]),
    (428,[9,32]),
    (4566,[0,33]),
    (1860,[3,34]),
    (5154,[18,34]),
    (261,[14,34]),
    (2356,[19,34]),
    (239,[11,34]),
    (965,[1,34]),
    (891,[35]),
    (2652,[3,35]),
    (1377,[13,35]),
    (966,[4,35]),
    (2444,[5,35]),
    (554,[22,35]),
    (143,[35,36]),
    (6,[19,35]),
    (5232,[8,35]),
    (1205,[21,35]),
    (3537,[27,35]),
    (206,[16,35]),
    (4149,[3,37]),
    (373,[13,37]),
    (587,[4,37]),
    (1710,[6,37]),
    (140,[11,37]),
    (6199,[16,37]),
    (10,[0,37]),
    (1361,[12,37]),
    (6193,[1,37]),
    (1224,[5,38]),
    (1394,[6,38]),
    (1405,[14,38]),
    (67,[11,38]),
    (2447,[27,38]),
    (284,[12,38]),
    (319,[15,38]),
    (86,[2,38]),
    (117,[13,39]),
    (6381,[4,39]),
    (1525,[16,39]),
    (304,[17,39]),
    (121,[22,40]),
    (4181,[19,40]),
    (744,[1,41]),
    (4433,[42]),
    (456,[3,42]),
    (932,[13,42]),
    (488,[6,42]),
    (7924,[10,42]),
    (5874,[36,42]),
    (1051,[19,42]),
    (248,[26,42]),
    (319,[11,42]),
    (6137,[20,42]),
    (773,[15,42]),
    (1462,[6,43]),
    (100,[22,43]),
    (1476,[14,43]),
    (1562,[19,43]),
    (1253,[16,43]),
    (49,[17,43]),
    (3524,[14,44]),
    (148,[11,44]),
    (815,[2,44]),
    (2616,[6,45]),
    (1980,[14,45]),
    (178,[7,45]),
    (671,[25,45]),
    (5179,[8,45]),
    (3368,[6,46]),
    (178,[2,46]),
    (2162,[0,47]),
    (5232,[19,48]),
    (2861,[17,48]),
    (176,[2,48]),
    (3822,[49]),
    (1919,[3,49]),
    (1890,[13,49]),
    (201,[4,49]),
    (1206,[5,49]),
    (59,[22,49]),
    (5179,[18,49]),
    (1512,[14,49]),
    (2417,[19,49]),
    (1599,[13,50]),
    (244,[4,50]),
    (9176,[19,50]),
    (16,[24,50]),
    (4759,[17,50]),
    (3652,[51]),
    (359,[3,51]),
    (7566,[4,51]),
    (2003,[5,51]),
    (2739,[6,51]),
    (740,[22,51]),
    (1253,[10,51]),
    (360,[36,51]),
    (2513,[19,51]),
    (6291,[24,51]),
    (4005,[20,51]),
    (955,[2,51]),
    (6494,[52]),
    (1620,[3,52]),
    (247,[13,52]),
    (149,[5,52]),
    (2739,[6,52]),
    (1253,[10,52]),
    (2513,[19,52]),
    (6166,[24,52]),
    (10000,[11,52]),
    (183,[0,52]),
    (2492,[20,52]),
    (1575,[15,52]),
    (7608,[53]),
    (645,[3,53]),
    (241,[13,53]),
    (280,[4,53]),
    (100,[5,53]),
    (2021,[6,53]),
    (124,[36,53]),
    (180,[23,53]),
    (3537,[19,53]),
    (206,[24,53]),
    (5946,[21,53]),
    (716,[54]),
    (29,[6,54]),
    (5179,[9,54]),
    (5100,[25,54]),
    (52,[28,54]),
    (197,[26,54]),
    (121,[11,54]),
    (13,[16,54]),
    (7088,[12,54]),
    (296,[2,54]),
    (176,[5,55]),
    (124,[0,56]),
    (24,[7,57]),
    (3752,[16,57]),
    (1103,[17,58]),
    (2417,[19,59]),
    (2533,[17,60]),
    (49,[4,61]),
    (180,[22,61]),
    (66,[14,61]),
    (6570,[8,61]),
    (2027,[27,61]),
    (88,[17,61]),
    (1462,[9,62]),
    (361,[25,62]),
    (436,[2,62]),
    (180,[11,63]),
    (5979,[21,63]),
    (1253,[16,63]),
    (244,[15,63]),
    (49,[15,64]),
    (794,[17,64]),
    (304,[17,65]),
    (932,[66]),
    (1541,[0,67]),
    (907,[0,68]),
    (918,[0,69]),
    (2602,[0,70]),
    (3480,[0,71])]⟩

theorem terminalRootppppmppmppp_checked : combinationRootppppmppmppp.check polynomialsRootppppmppmppp boxRootppppmppmppp = true := by decide +kernel

theorem caseRootppppmppmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmppp) : False :=
  Combination.false_of_check (boxRootppppmppmppp_sound S hp) (factorsRootppppmppmppp_sound S hp) terminalRootppppmppmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
