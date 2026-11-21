module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmppp

/-! Exact signed and affine deductions for rootppppmmpppm. -/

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

def pathRootppppmmpppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) false]

def inputRootppppmmpppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((107797/1000000),(617011/1000000)),((139983/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(88151/125000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppm) : inputRootppppmmpppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppm) (by decide +kernel) hp))) (boxRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpppm : List SignStep := [
   .box (0,5,9) true (16858675587/200000000000),
   .box (0,6,9) true (-7811147113/50000000000),
   .box (0,7,9) true (-8274888071/250000000000),
   .box (1,4,5) false (12280214151/1000000000000),
   .box (3,5,9) false (-6335729811/1000000000000),
   .box (3,6,9) false (16677520531/200000000000),
   .box (4,5,8) true (71329139399/1000000000000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (1,6,3) true⟩,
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
   .extreme 0 2 true ⟨(3,4,6),[],0,Bracket.fact (4,6,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false)]

def tableRootppppmmpppm : List SFact := conclusions (initial ++ pathRootppppmmpppm) traceRootppppmmpppm

theorem signsRootppppmmpppm_checked :
    replaySigns inputRootppppmmpppm (initial ++ pathRootppppmmpppm) traceRootppppmmpppm = some tableRootppppmmpppm := by decide +kernel

theorem signsRootppppmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppm) : AllHold (SFact.Holds V) tableRootppppmmpppm :=
  S.stage_signs hp (inputRootppppmmpppm_sound S hp) signsRootppppmmpppm_checked

def seedsRootppppmmpppm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨17,true,(196401/1000000)⟩ 0,(196401/1000000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨69,true,(79173/250000)⟩ 2,(79173/250000)),
   (.floor (0,8,9) true,(22025387183/50000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(143897/1000000)⟩ 3,(143897/1000000)),
   (.ancestor ⟨127,true,(4109/20000)⟩ 4,(4109/20000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨138,true,(10837/31250)⟩ 5,(10837/31250)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 6,(60101/500000)),
   (.ancestor ⟨156,true,(26657/250000)⟩ 7,(26657/250000)),
   (.ancestor ⟨157,true,(106961/1000000)⟩ 8,(106961/1000000)),
   (.ancestor ⟨167,true,(5043/50000)⟩ 9,(5043/50000)),
   (.ancestor ⟨178,true,(125031/1000000)⟩ 10,(125031/1000000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨257,true,(3161/25000)⟩ 11,(3161/25000)),
   (.ancestor ⟨258,true,(99101/1000000)⟩ 12,(99101/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨278,true,(26261/250000)⟩ 13,(26261/250000)),
   (.ancestor ⟨279,true,(69449/500000)⟩ 14,(69449/500000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨369,true,(297483/1000000)⟩ 15,(297483/1000000)),
   (.ancestor ⟨378,true,(128753/1000000)⟩ 16,(128753/1000000)),
   (.ancestor ⟨379,true,(111483/1000000)⟩ 17,(111483/1000000)),
   (.ancestor ⟨389,true,(83309/250000)⟩ 18,(83309/250000)),
   (.ancestor ⟨469,true,(38869/125000)⟩ 19,(38869/125000)),
   (.ancestor ⟨479,true,(15619/125000)⟩ 20,(15619/125000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨17,false,(147387/250000)⟩ 21,(147387/250000)),
   (.ancestor ⟨79,false,(307019/500000)⟩ 22,(307019/500000)),
   (.ancestor ⟨127,false,(6347/12500)⟩ 23,(6347/12500)),
   (.ancestor ⟨134,false,(153/500)⟩ 24,(153/500)),
   (.ancestor ⟨136,false,(9912/15625)⟩ 25,(9912/15625)),
   (.ancestor ⟨137,false,(39531/100000)⟩ 26,(39531/100000)),
   (.cap (2,3,4) true .box,(120361209231/200000000000)),
   (.ancestor ⟨237,false,(58131/100000)⟩ 27,(58131/100000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨269,false,(466201/1000000)⟩ 28,(466201/1000000)),
   (.ancestor ⟨349,false,(7137/20000)⟩ 29,(7137/20000)),
   (.ancestor ⟨369,false,(126087/200000)⟩ 30,(126087/200000))]

def ancestorsRootppppmmpppm : Array Endpoint := #[
   ⟨17,true,(196401/1000000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨69,true,(79173/250000)⟩,
   ⟨126,true,(143897/1000000)⟩,
   ⟨127,true,(4109/20000)⟩,
   ⟨138,true,(10837/31250)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(26657/250000)⟩,
   ⟨157,true,(106961/1000000)⟩,
   ⟨167,true,(5043/50000)⟩,
   ⟨178,true,(125031/1000000)⟩,
   ⟨257,true,(3161/25000)⟩,
   ⟨258,true,(99101/1000000)⟩,
   ⟨278,true,(26261/250000)⟩,
   ⟨279,true,(69449/500000)⟩,
   ⟨369,true,(297483/1000000)⟩,
   ⟨378,true,(128753/1000000)⟩,
   ⟨379,true,(111483/1000000)⟩,
   ⟨389,true,(83309/250000)⟩,
   ⟨469,true,(38869/125000)⟩,
   ⟨479,true,(15619/125000)⟩,
   ⟨17,false,(147387/250000)⟩,
   ⟨79,false,(307019/500000)⟩,
   ⟨127,false,(6347/12500)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨136,false,(9912/15625)⟩,
   ⟨137,false,(39531/100000)⟩,
   ⟨237,false,(58131/100000)⟩,
   ⟨269,false,(466201/1000000)⟩,
   ⟨349,false,(7137/20000)⟩,
   ⟨369,false,(126087/200000)⟩]

theorem seedsRootppppmmpppm_checked :
    (seedsRootppppmmpppm.all (fun (b,v) => b.check inputRootppppmmpppm tableRootppppmmpppm ancestorsRootppppmmpppm v)) = true := by decide +kernel

private theorem ancestorRootppppmmpppmValue0 :
    recordAt recordsRootppppmmppp 2 = (⟨17,true,(196401/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue1 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue2 :
    recordAt recordsRootppppmmppp 63 = (⟨69,true,(79173/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue3 :
    recordAt recordsRootppppmmppp 11 = (⟨126,true,(143897/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue4 :
    recordAt recordsRootppppmmppp 12 = (⟨127,true,(4109/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue5 :
    recordAt recordsRootppppmmppp 14 = (⟨138,true,(10837/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue6 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue7 :
    recordAt recordsRootppppmmppp 15 = (⟨156,true,(26657/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue8 :
    recordAt recordsRootppppmmppp 16 = (⟨157,true,(106961/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue9 :
    recordAt recordsRootppppmmppp 17 = (⟨167,true,(5043/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue10 :
    recordAt recordsRootppppmmppp 19 = (⟨178,true,(125031/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue11 :
    recordAt recordsRootppppmmppp 56 = (⟨257,true,(3161/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue12 :
    recordAt recordsRootppppmmppp 55 = (⟨258,true,(99101/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue13 :
    recordAt recordsRootppppmmppp 25 = (⟨278,true,(26261/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue14 :
    recordAt recordsRootppppmmppp 26 = (⟨279,true,(69449/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue15 :
    recordAt recordsRootppppmmppp 29 = (⟨369,true,(297483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue16 :
    recordAt recordsRootppppmmppp 30 = (⟨378,true,(128753/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue17 :
    recordAt recordsRootppppmmppp 31 = (⟨379,true,(111483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue18 :
    recordAt recordsRootppppmmppp 32 = (⟨389,true,(83309/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue19 :
    recordAt recordsRootppppmmppp 33 = (⟨469,true,(38869/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue20 :
    recordAt recordsRootppppmmppp 34 = (⟨479,true,(15619/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue21 :
    recordAt recordsRootppppmmppp 38 = (⟨17,false,(147387/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue22 :
    recordAt recordsRootppppmmppp 41 = (⟨79,false,(307019/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue23 :
    recordAt recordsRootppppmmppp 42 = (⟨127,false,(6347/12500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue24 :
    recordAt recordsRootppppmmppp 43 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue25 :
    recordAt recordsRootppppmmppp 44 = (⟨136,false,(9912/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue26 :
    recordAt recordsRootppppmmppp 45 = (⟨137,false,(39531/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue27 :
    recordAt recordsRootppppmmppp 47 = (⟨237,false,(58131/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue28 :
    recordAt recordsRootppppmmppp 48 = (⟨269,false,(466201/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue29 :
    recordAt recordsRootppppmmppp 49 = (⟨349,false,(7137/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmValue30 :
    recordAt recordsRootppppmmppp 50 = (⟨369,false,(126087/200000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppm) : RecordsHold A ancestorsRootppppmmpppm := by
  intro i hi
  have h : i < 31 := hi
  interval_cases i
  · change (⟨17,true,(196401/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue0 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 2)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 141)
  · change (⟨69,true,(79173/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue2 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 63)
  · change (⟨126,true,(143897/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue3 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 11)
  · change (⟨127,true,(4109/20000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue4 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 12)
  · change (⟨138,true,(10837/31250)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue5 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 14)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(26657/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue7 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 15)
  · change (⟨157,true,(106961/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue8 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 16)
  · change (⟨167,true,(5043/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue9 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 17)
  · change (⟨178,true,(125031/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue10 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 19)
  · change (⟨257,true,(3161/25000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue11 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 56)
  · change (⟨258,true,(99101/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue12 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 55)
  · change (⟨278,true,(26261/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue13 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 25)
  · change (⟨279,true,(69449/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue14 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 26)
  · change (⟨369,true,(297483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue15 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 29)
  · change (⟨378,true,(128753/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue16 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 30)
  · change (⟨379,true,(111483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue17 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 31)
  · change (⟨389,true,(83309/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue18 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 32)
  · change (⟨469,true,(38869/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue19 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 33)
  · change (⟨479,true,(15619/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue20 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 34)
  · change (⟨17,false,(147387/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue21 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 38)
  · change (⟨79,false,(307019/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue22 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 41)
  · change (⟨127,false,(6347/12500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue23 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 42)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue24 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 43)
  · change (⟨136,false,(9912/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue25 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 44)
  · change (⟨137,false,(39531/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue26 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 45)
  · change (⟨237,false,(58131/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue27 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 47)
  · change (⟨269,false,(466201/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue28 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 48)
  · change (⟨349,false,(7137/20000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue29 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 49)
  · change (⟨369,false,(126087/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmValue30 ▸ (S.area_record (recordsRootppppmmppp_sound S (scope_sound (earlier := pathRootppppmmppp) (later := pathRootppppmmpppm) (by decide +kernel) hp)) 50)

def stepsRootppppmmpppm : List AreaStep := [
   ⟨.ordinary (.relation (.six 6 7 0 2 3 9)) [3,36,7,26,5,29,47],⟨67,true,(16743/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [38,11,4,1,51,19,26],⟨567,true,(49433/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [51,16,36,0,9,14,43],⟨79,true,(149243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 7 8 9)) [37,3,10,22,53,23,47],⟨78,true,(189951/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [38,11,4,1,54,20,27],⟨578,true,(29413/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [38,11,4,1,53,21,28],⟨579,true,(105277/1000000)⟩⟩]

def recordsRootppppmmpppm : Array Endpoint := recordsThrough seedsRootppppmmpppm stepsRootppppmmpppm 6

theorem recordsRootppppmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppm) : RecordsHold A recordsRootppppmmpppm := by
  have hsigns := signsRootppppmmpppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpppm_sound S hp) (ancestorsRootppppmmpppm_sound S hp) seedsRootppppmmpppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpppm stepsRootppppmmpppm 6) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmpppm.drop 0).take 6) (by decide +kernel)
  exact h0

def factorsRootppppmmpppm : List PhysicalFactor := [
   ⟨.endpoint (0,3,5) true 6,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,5,9) true 8,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.relation (.quad (0,2,8,3) [6] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,4,7) [6] true (.standard 0),(2,3,7),(2,3,4),(2,4,7),true,true,true,(2697/5000),22,45⟩,[((22219222624551/200000000000000),[]),((651/2500),[1]),((68281209231/200000000000),[1,2]),((-120361209231/200000000000),[1,9]),((-279/1000),[2,3]),((-12481209231/200000000000),[2,8]),((2697/5000),[3,9]),((-2697/5000),[8]),((12481209231/200000000000),[9])]⟩]

def polynomialsRootppppmmpppm : List Polynomial := factorsRootppppmmpppm.map PhysicalFactor.polynomial

theorem factorsRootppppmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppm) : ∀ p ∈ polynomialsRootppppmmpppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmpppm_sound S hp) (signsRootppppmmpppm_sound S hp) (recordsRootppppmmpppm_sound S hp)
  decide +kernel

def midRootppppmmpppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((107797/1000000),(617011/1000000)),((139983/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(88151/125000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmpppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395423/1000000),(10993/12500)),((108107/1000000),(617011/1000000)),((142911/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(174633/250000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmpppm : List Cut := [
   ⟨2,2,true,(461749/1000000)⟩,
   ⟨3,8,false,(174633/250000)⟩,
   ⟨0,5,true,(5711/40000)⟩,
   ⟨1,4,true,(27023/250000)⟩,
   ⟨0,5,true,(142911/1000000)⟩,
   ⟨1,4,true,(108107/1000000)⟩]

theorem midRootppppmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppm) : midRootppppmmpppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmpppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmpppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppm) : boxRootppppmmpppm.Holds x := by
  have hb := midRootppppmmpppm_sound S hp
  have hf := factorsRootppppmmpppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395423/1000000),(10993/12500)),((108107/1000000),(617011/1000000)),((142911/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(174633/250000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmpppm.drop 0).take 6) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
