module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmpppm

/-! Exact signed and affine deductions for rootppppmmpppmm. -/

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

def pathRootppppmmpppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) false,Bracket.fact (0,5,7) false]

def inputRootppppmmpppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395423/1000000),(10993/12500)),((108107/1000000),(617011/1000000)),((142911/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(174633/250000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmm) : inputRootppppmmpppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmpppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmm) (by decide +kernel) hp))) (boxRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpppmm : List SignStep := [
   .box (0,5,9) true (16806863799/200000000000),
   .box (0,6,9) true (-7811147113/50000000000),
   .box (0,7,9) true (-8274888071/250000000000),
   .box (1,4,5) false (12133957081/1000000000000),
   .box (2,3,5) true (18312534297/200000000000),
   .box (3,5,9) false (-3915071581/200000000000),
   .box (3,6,9) false (12785212133/200000000000),
   .box (4,5,8) true (71329139399/1000000000000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (1,6,3) true⟩,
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

def tableRootppppmmpppmm : List SFact := conclusions (initial ++ pathRootppppmmpppmm) traceRootppppmmpppmm

theorem signsRootppppmmpppmm_checked :
    replaySigns inputRootppppmmpppmm (initial ++ pathRootppppmmpppmm) traceRootppppmmpppmm = some tableRootppppmmpppmm := by decide +kernel

theorem signsRootppppmmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmm) : AllHold (SFact.Holds V) tableRootppppmmpppmm :=
  S.stage_signs hp (inputRootppppmmpppmm_sound S hp) signsRootppppmmpppmm_checked

def seedsRootppppmmpppmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨67,true,(16743/125000)⟩ 1,(16743/125000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(995484827/2500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(143897/1000000)⟩ 2,(143897/1000000)),
   (.ancestor ⟨127,true,(4109/20000)⟩ 3,(4109/20000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(106961/1000000)⟩ 5,(106961/1000000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 6,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,7) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 7,(60101/500000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨279,true,(69449/500000)⟩ 8,(69449/500000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 9,(18341/125000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨369,true,(297483/1000000)⟩ 10,(297483/1000000)),
   (.ancestor ⟨378,true,(128753/1000000)⟩ 11,(128753/1000000)),
   (.ancestor ⟨379,true,(111483/1000000)⟩ 12,(111483/1000000)),
   (.ancestor ⟨389,true,(83309/250000)⟩ 13,(83309/250000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.ancestor ⟨469,true,(38869/125000)⟩ 14,(38869/125000)),
   (.ancestor ⟨479,true,(15619/125000)⟩ 15,(15619/125000)),
   (.ancestor ⟨579,true,(105277/1000000)⟩ 16,(105277/1000000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨17,false,(147387/250000)⟩ 17,(147387/250000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.ancestor ⟨79,false,(307019/500000)⟩ 18,(307019/500000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨127,false,(6347/12500)⟩ 19,(6347/12500)),
   (.ancestor ⟨134,false,(153/500)⟩ 20,(153/500)),
   (.ancestor ⟨136,false,(9912/15625)⟩ 21,(9912/15625)),
   (.ancestor ⟨137,false,(39531/100000)⟩ 22,(39531/100000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨269,false,(466201/1000000)⟩ 23,(466201/1000000)),
   (.ancestor ⟨349,false,(7137/20000)⟩ 24,(7137/20000)),
   (.ancestor ⟨369,false,(126087/200000)⟩ 25,(126087/200000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000))]

def ancestorsRootppppmmpppmm : Array Endpoint := #[
   ⟨29,true,(374863/1000000)⟩,
   ⟨67,true,(16743/125000)⟩,
   ⟨126,true,(143897/1000000)⟩,
   ⟨127,true,(4109/20000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨157,true,(106961/1000000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨279,true,(69449/500000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨369,true,(297483/1000000)⟩,
   ⟨378,true,(128753/1000000)⟩,
   ⟨379,true,(111483/1000000)⟩,
   ⟨389,true,(83309/250000)⟩,
   ⟨469,true,(38869/125000)⟩,
   ⟨479,true,(15619/125000)⟩,
   ⟨579,true,(105277/1000000)⟩,
   ⟨17,false,(147387/250000)⟩,
   ⟨79,false,(307019/500000)⟩,
   ⟨127,false,(6347/12500)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨136,false,(9912/15625)⟩,
   ⟨137,false,(39531/100000)⟩,
   ⟨269,false,(466201/1000000)⟩,
   ⟨349,false,(7137/20000)⟩,
   ⟨369,false,(126087/200000)⟩]

theorem seedsRootppppmmpppmm_checked :
    (seedsRootppppmmpppmm.all (fun (b,v) => b.check inputRootppppmmpppmm tableRootppppmmpppmm ancestorsRootppppmmpppmm v)) = true := by decide +kernel

private theorem ancestorRootppppmmpppmmValue0 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue1 :
    recordAt recordsRootppppmmpppm 51 = (⟨67,true,(16743/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue2 :
    recordAt recordsRootppppmmpppm 12 = (⟨126,true,(143897/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue3 :
    recordAt recordsRootppppmmpppm 13 = (⟨127,true,(4109/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue5 :
    recordAt recordsRootppppmmpppm 18 = (⟨157,true,(106961/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue6 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue7 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue8 :
    recordAt recordsRootppppmmpppm 28 = (⟨279,true,(69449/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue9 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue10 :
    recordAt recordsRootppppmmpppm 30 = (⟨369,true,(297483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue11 :
    recordAt recordsRootppppmmpppm 31 = (⟨378,true,(128753/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue12 :
    recordAt recordsRootppppmmpppm 32 = (⟨379,true,(111483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue13 :
    recordAt recordsRootppppmmpppm 33 = (⟨389,true,(83309/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue14 :
    recordAt recordsRootppppmmpppm 34 = (⟨469,true,(38869/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue15 :
    recordAt recordsRootppppmmpppm 35 = (⟨479,true,(15619/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue16 :
    recordAt recordsRootppppmmpppm 56 = (⟨579,true,(105277/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue17 :
    recordAt recordsRootppppmmpppm 39 = (⟨17,false,(147387/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue18 :
    recordAt recordsRootppppmmpppm 40 = (⟨79,false,(307019/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue19 :
    recordAt recordsRootppppmmpppm 41 = (⟨127,false,(6347/12500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue20 :
    recordAt recordsRootppppmmpppm 42 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue21 :
    recordAt recordsRootppppmmpppm 43 = (⟨136,false,(9912/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue22 :
    recordAt recordsRootppppmmpppm 44 = (⟨137,false,(39531/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue23 :
    recordAt recordsRootppppmmpppm 48 = (⟨269,false,(466201/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue24 :
    recordAt recordsRootppppmmpppm 49 = (⟨349,false,(7137/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmValue25 :
    recordAt recordsRootppppmmpppm 50 = (⟨369,false,(126087/200000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmm) : RecordsHold A ancestorsRootppppmmpppmm := by
  intro i hi
  have h : i < 26 := hi
  interval_cases i
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 141)
  · change (⟨67,true,(16743/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue1 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 51)
  · change (⟨126,true,(143897/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue2 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 12)
  · change (⟨127,true,(4109/20000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue3 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 13)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 137)
  · change (⟨157,true,(106961/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue5 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 18)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 131)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 136)
  · change (⟨279,true,(69449/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue8 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 28)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 127)
  · change (⟨369,true,(297483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue10 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 30)
  · change (⟨378,true,(128753/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue11 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 31)
  · change (⟨379,true,(111483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue12 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 32)
  · change (⟨389,true,(83309/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue13 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 33)
  · change (⟨469,true,(38869/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue14 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 34)
  · change (⟨479,true,(15619/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue15 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 35)
  · change (⟨579,true,(105277/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue16 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 56)
  · change (⟨17,false,(147387/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue17 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 39)
  · change (⟨79,false,(307019/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue18 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 40)
  · change (⟨127,false,(6347/12500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue19 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 41)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue20 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 42)
  · change (⟨136,false,(9912/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue21 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 43)
  · change (⟨137,false,(39531/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue22 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 44)
  · change (⟨269,false,(466201/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue23 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 48)
  · change (⟨349,false,(7137/20000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue24 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 49)
  · change (⟨369,false,(126087/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmValue25 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmm) (by decide +kernel) hp)) 50)

def stepsRootppppmmpppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [10,11,45],⟨79,true,(291277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [27,3,19,8,52],⟨129,true,(4609/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [48,15,6,2,65,24,32],⟨579,true,(2447/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,2,3,false⟩) [50,21,10,2,4,13,26],⟨235,true,(68893/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [53,67,11,10,49,58,19],⟨135,false,(654937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,9,false⟩) [54,26,18,17,3,51,52],⟨79,false,(612459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [63,46,40,36,13,16,66],⟨127,true,(102837/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [10,11,67],⟨79,true,(6167/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,71,18],⟨237,false,(290543/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,26,71],⟨137,false,(197543/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [13,23,15,19,69],⟨129,true,(23123/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,71,30,13,73],⟨126,true,(35997/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [27,30,25,32,73],⟨269,true,(133301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 3 5)) [13,11,68,3,15,9,51],⟨135,true,(3423/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [30,19,46,13,77,18,57],⟨279,true,(69453/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [48,15,6,2,72,24,79],⟨579,true,(124403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [70,80,11,10,49,74,19],⟨135,false,(654323/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [73,36,30,25,27,79],⟨269,true,(66651/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [59,38,82,25,54,19],⟨136,false,(634313/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [59,38,82,25,59],⟨369,false,(315191/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [59,38,82,25,60,62],⟨469,false,(156217/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [84,46,40,36,13,76,75],⟨127,true,(205961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,1,5,false⟩) [64,47,40,39,78,22,23],⟨157,true,(107847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [85,46,44,42,34,37,41],⟨378,true,(64377/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [87,2,10],⟨17,true,(293847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [10,11,80],⟨79,true,(310403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,86,18],⟨237,false,(580799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,26,86],⟨137,false,(394799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [88,40,47],⟨389,true,(333237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [13,23,15,19,81],⟨129,true,(115723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,86,30,13,91],⟨126,true,(28821/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [27,30,25,79,91],⟨269,true,(16671/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [30,19,46,13,96,18,83],⟨279,true,(8683/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [13,46,19,30,94,36,59],⟨167,true,(2019/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [36,18,98],⟨136,true,(5739/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [48,15,6,2,90,24,97],⟨579,true,(124653/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [70,100,11,10,49,92,19],⟨135,false,(16357/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [54,25,99,95,48,49],⟨16,false,(150433/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [83,36,98,18,20,35,43],⟨479,true,(24991/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [91,36,30,25,27,97],⟨269,true,(133371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [59,38,104,25,54,19],⟨136,false,(634243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [59,38,104,25,59],⟨369,false,(630313/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [59,38,104,25,60,62],⟨469,false,(124967/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [106,46,40,36,13,95,94],⟨127,true,(41213/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,8,false⟩) [107,46,103,42,29,31,33],⟨278,true,(21009/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [107,46,103,42,34,37,93],⟨378,true,(32189/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [10,11,100],⟨79,true,(310653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,108,18],⟨237,false,(116139/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,26,108],⟨137,false,(78939/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [110,40,47],⟨389,true,(333239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [103,42,46],⟨469,true,(62191/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [13,23,15,19,101],⟨129,true,(115731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,108,30,13,112],⟨126,true,(36037/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [27,30,25,97,112],⟨269,true,(26679/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [30,19,46,13,118,18,105],⟨279,true,(138947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [13,46,19,30,116,36,59],⟨167,true,(100951/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [48,15,6,2,111,24,119],⟨579,true,(24937/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [70,121,11,10,49,113,19],⟨135,false,(81783/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [105,36,120,18,20,35,115],⟨479,true,(124959/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [112,36,30,25,27,119],⟨269,true,(66699/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [59,38,124,25,54,19],⟨136,false,(126843/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [59,38,124,25,59],⟨369,false,(315143/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [59,38,124,25,60,62],⟨469,false,(312411/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [126,46,40,36,13,117,116],⟨127,true,(103041/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [127,46,123,42,34,37,114],⟨378,true,(128757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [10,11,121],⟨79,true,(62137/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,128,18],⟨237,false,(290339/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,26,128],⟨137,false,(197339/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [129,40,47],⟨389,true,(8331/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [123,42,46],⟨469,true,(310959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [13,23,15,19,122],⟨129,true,(57867/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,128,30,13,131],⟨126,true,(72077/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [27,30,25,119,131],⟨269,true,(66701/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [30,19,46,13,137,18,125],⟨279,true,(69477/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [13,46,19,30,135,36,59],⟨167,true,(12619/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [36,18,139],⟨136,true,(35869/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [48,15,6,2,130,24,138],⟨579,true,(12469/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [70,141,11,10,49,132,19],⟨135,false,(654261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [125,36,139,18,20,35,134],⟨479,true,(124961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [131,36,30,25,135,19,24],⟨169,true,(100997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [131,36,30,25,27,138],⟨269,true,(133403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [59,38,145,25,54,19],⟨136,false,(63421/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [59,38,145,25,59],⟨369,false,(630281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [59,38,145,25,60,62],⟨469,false,(624819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [147,46,40,36,13,136,135],⟨127,true,(41217/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [148,46,143,42,34,37,133],⟨378,true,(64379/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [10,11,141],⟨79,true,(31069/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,149,18],⟨237,false,(23227/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [150,40,47],⟨389,true,(333241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [143,42,46],⟨469,true,(310961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [25,149,30,13,152],⟨126,true,(36039/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [27,30,25,138,152],⟨269,true,(33351/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [30,19,46,13,156,18,146],⟨279,true,(34739/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [59,25,156],⟨369,false,(15757/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [158,46,40,36,13,155,135],⟨127,true,(103043/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [54,159,18],⟨237,false,(290337/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [27,30,25,157,160],⟨269,true,(26681/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [59,38,161,25,60,62],⟨469,false,(312409/500000)⟩⟩]

def recordsRootppppmmpppmm : Array Endpoint := recordsThrough seedsRootppppmmpppmm stepsRootppppmmpppmm 98

theorem recordsRootppppmmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmm) : RecordsHold A recordsRootppppmmpppmm := by
  have hsigns := signsRootppppmmpppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpppmm_sound S hp) (ancestorsRootppppmmpppmm_sound S hp) seedsRootppppmmpppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpppmm stepsRootppppmmpppmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmpppmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmpppmm stepsRootppppmmpppmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmpppmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmpppmm stepsRootppppmmpppmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmpppmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmpppmm stepsRootppppmmpppmm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmpppmm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmpppmm stepsRootppppmmpppmm 98) :=
    S.run_area hsigns h3 (ss := (stepsRootppppmmpppmm.drop 96).take 2) (by decide +kernel)
  exact h4

def factorsRootppppmmpppmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,7,1),5,2,4,false⟩,50,87,2,10,5,28,14⟩,[((-27500193/1000000000),[]),((93/1000),[0,1]),((-93/1000),[0,3]),((295701/1000000),[1]),((-147387/250000),[1,5]),((93/1000),[1,9]),((147387/250000),[3,5]),((-93/1000),[3,9]),((-147387/250000),[4]),((93/1000),[8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,160,36,30,25,0,1,89⟩,[((-42083523/500000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((290337/500000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(4,9,6),7,0,2,false⟩,162,46,42,143,5,8,7⟩,[((-29188701/1000000000),[]),((-93/1000),[1]),((-124961/1000000),[1,7]),((312409/500000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (2,3,5) true 68,[((-68893/200000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (4,6,9) false 154,[((-310961/1000000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,6) false 140,[((-35869/125000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,7) false 89,[((-293847/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,7,9) true 151,[((-31069/100000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,7) false 10,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 11,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩]

def polynomialsRootppppmmpppmm : List Polynomial := factorsRootppppmmpppmm.map PhysicalFactor.polynomial

theorem factorsRootppppmmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmm) : ∀ p ∈ polynomialsRootppppmmpppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmpppmm_sound S hp) (signsRootppppmmpppmm_sound S hp) (recordsRootppppmmpppmm_sound S hp)
  decide +kernel

def midRootppppmmpppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395423/1000000),(10993/12500)),((108107/1000000),(617011/1000000)),((142911/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(174633/250000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmpppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395437/1000000),(10993/12500)),((28329/250000),(134717/250000)),((192189/1000000),(599997/1000000)),((22393/50000),(171459/200000)),((37733/200000),(74101/125000)),((349173/1000000),(174633/250000)),((364079/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmpppmm : List Cut := [
   ⟨4,3,true,(395437/1000000)⟩,
   ⟨6,8,true,(41751/125000)⟩,
   ⟨8,5,true,(189477/1000000)⟩,
   ⟨9,4,true,(113029/1000000)⟩,
   ⟨7,8,true,(349173/1000000)⟩,
   ⟨3,4,false,(285059/500000)⟩,
   ⟨5,7,false,(74101/125000)⟩,
   ⟨0,4,false,(540181/1000000)⟩,
   ⟨1,6,true,(22393/50000)⟩,
   ⟨2,9,true,(364079/1000000)⟩,
   ⟨8,5,true,(192047/1000000)⟩,
   ⟨9,4,true,(113301/1000000)⟩,
   ⟨0,4,false,(538937/1000000)⟩,
   ⟨8,5,true,(192189/1000000)⟩,
   ⟨9,4,true,(28329/250000)⟩,
   ⟨0,4,false,(134717/250000)⟩]

theorem midRootppppmmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmm) : midRootppppmmpppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmpppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmpppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmm) : boxRootppppmmpppmm.Holds x := by
  have hb := midRootppppmmpppmm_sound S hp
  have hf := factorsRootppppmmpppmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395437/1000000),(10993/12500)),((28329/250000),(134717/250000)),((192189/1000000),(599997/1000000)),((22393/50000),(171459/200000)),((37733/200000),(74101/125000)),((349173/1000000),(174633/250000)),((364079/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmpppmm.drop 0).take 16) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
