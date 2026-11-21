module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmpppm

/-! Exact signed and affine deductions for rootppppmmpppmp. -/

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
set_option Elab.async false

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

def pathRootppppmmpppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) false,Bracket.fact (0,5,7) true]

def inputRootppppmmpppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395423/1000000),(10993/12500)),((108107/1000000),(617011/1000000)),((142911/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(174633/250000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmp) : inputRootppppmmpppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmpppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmp) (by decide +kernel) hp))) (boxRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpppmp : List SignStep := [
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
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false)]

def tableRootppppmmpppmp : List SFact := conclusions (initial ++ pathRootppppmmpppmp) traceRootppppmmpppmp

theorem signsRootppppmmpppmp_checked :
    replaySigns inputRootppppmmpppmp (initial ++ pathRootppppmmpppmp) traceRootppppmmpppmp = some tableRootppppmmpppmp := by decide +kernel

theorem signsRootppppmmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmp) : AllHold (SFact.Holds V) tableRootppppmmpppmp :=
  S.stage_signs hp (inputRootppppmmpppmp_sound S hp) signsRootppppmmpppmp_checked

def seedsRootppppmmpppmp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.ancestor ⟨17,true,(196401/1000000)⟩ 0,(196401/1000000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 1,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,3,9) true [5,7],(347/500)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.ancestor ⟨69,true,(79173/250000)⟩ 3,(79173/250000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(143897/1000000)⟩ 4,(143897/1000000)),
   (.ancestor ⟨127,true,(4109/20000)⟩ 5,(4109/20000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨138,true,(10837/31250)⟩ 6,(10837/31250)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 7,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(26657/250000)⟩ 8,(26657/250000)),
   (.ancestor ⟨157,true,(106961/1000000)⟩ 9,(106961/1000000)),
   (.ancestor ⟨167,true,(5043/50000)⟩ 10,(5043/50000)),
   (.ancestor ⟨178,true,(125031/1000000)⟩ 11,(125031/1000000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 12,(121583/1000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(3161/25000)⟩ 13,(3161/25000)),
   (.ancestor ⟨258,true,(99101/1000000)⟩ 14,(99101/1000000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 15,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨278,true,(26261/250000)⟩ 16,(26261/250000)),
   (.ancestor ⟨279,true,(69449/500000)⟩ 17,(69449/500000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 18,(18341/125000)),
   (.ancestor ⟨379,true,(111483/1000000)⟩ 19,(111483/1000000)),
   (.ancestor ⟨389,true,(83309/250000)⟩ 20,(83309/250000)),
   (.ancestor ⟨567,true,(49433/500000)⟩ 21,(49433/500000)),
   (.ancestor ⟨578,true,(29413/250000)⟩ 22,(29413/250000)),
   (.ancestor ⟨579,true,(105277/1000000)⟩ 23,(105277/1000000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(3196047113/12500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨136,false,(9912/15625)⟩ 24,(9912/15625)),
   (.cap (1,3,9) true .box,(245555229783/500000000000)),
   (.ancestor ⟨237,false,(58131/100000)⟩ 25,(58131/100000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨369,false,(126087/200000)⟩ 26,(126087/200000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000))]

def ancestorsRootppppmmpppmp : Array Endpoint := #[
   ⟨17,true,(196401/1000000)⟩,
   ⟨18,true,(404027/1000000)⟩,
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
   ⟨189,true,(121583/1000000)⟩,
   ⟨257,true,(3161/25000)⟩,
   ⟨258,true,(99101/1000000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨278,true,(26261/250000)⟩,
   ⟨279,true,(69449/500000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨379,true,(111483/1000000)⟩,
   ⟨389,true,(83309/250000)⟩,
   ⟨567,true,(49433/500000)⟩,
   ⟨578,true,(29413/250000)⟩,
   ⟨579,true,(105277/1000000)⟩,
   ⟨136,false,(9912/15625)⟩,
   ⟨237,false,(58131/100000)⟩,
   ⟨369,false,(126087/200000)⟩]

theorem seedsRootppppmmpppmp_checked :
    (seedsRootppppmmpppmp.all (fun (b,v) => b.check inputRootppppmmpppmp tableRootppppmmpppmp ancestorsRootppppmmpppmp v)) = true := by decide +kernel

private theorem ancestorRootppppmmpppmpValue0 :
    recordAt recordsRootppppmmpppm 2 = (⟨17,true,(196401/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue1 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue3 :
    recordAt recordsRootppppmmpppm 9 = (⟨69,true,(79173/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue4 :
    recordAt recordsRootppppmmpppm 12 = (⟨126,true,(143897/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue5 :
    recordAt recordsRootppppmmpppm 13 = (⟨127,true,(4109/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue6 :
    recordAt recordsRootppppmmpppm 15 = (⟨138,true,(10837/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue7 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue8 :
    recordAt recordsRootppppmmpppm 17 = (⟨156,true,(26657/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue9 :
    recordAt recordsRootppppmmpppm 18 = (⟨157,true,(106961/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue10 :
    recordAt recordsRootppppmmpppm 19 = (⟨167,true,(5043/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue11 :
    recordAt recordsRootppppmmpppm 20 = (⟨178,true,(125031/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue12 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue13 :
    recordAt recordsRootppppmmpppm 24 = (⟨257,true,(3161/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue14 :
    recordAt recordsRootppppmmpppm 25 = (⟨258,true,(99101/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue15 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue16 :
    recordAt recordsRootppppmmpppm 27 = (⟨278,true,(26261/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue17 :
    recordAt recordsRootppppmmpppm 28 = (⟨279,true,(69449/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue18 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue19 :
    recordAt recordsRootppppmmpppm 32 = (⟨379,true,(111483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue20 :
    recordAt recordsRootppppmmpppm 33 = (⟨389,true,(83309/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue21 :
    recordAt recordsRootppppmmpppm 52 = (⟨567,true,(49433/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue22 :
    recordAt recordsRootppppmmpppm 55 = (⟨578,true,(29413/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue23 :
    recordAt recordsRootppppmmpppm 56 = (⟨579,true,(105277/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue24 :
    recordAt recordsRootppppmmpppm 43 = (⟨136,false,(9912/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue25 :
    recordAt recordsRootppppmmpppm 46 = (⟨237,false,(58131/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmpValue26 :
    recordAt recordsRootppppmmpppm 50 = (⟨369,false,(126087/200000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmp) : RecordsHold A ancestorsRootppppmmpppmp := by
  intro i hi
  have h : i < 27 := hi
  interval_cases i
  · change (⟨17,true,(196401/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue0 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 2)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 135)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 141)
  · change (⟨69,true,(79173/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue3 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 9)
  · change (⟨126,true,(143897/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue4 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 12)
  · change (⟨127,true,(4109/20000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue5 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 13)
  · change (⟨138,true,(10837/31250)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue6 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 15)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(26657/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue8 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 17)
  · change (⟨157,true,(106961/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue9 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 18)
  · change (⟨167,true,(5043/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue10 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 19)
  · change (⟨178,true,(125031/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue11 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 20)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 134)
  · change (⟨257,true,(3161/25000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue13 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 24)
  · change (⟨258,true,(99101/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue14 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 25)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue15 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 132)
  · change (⟨278,true,(26261/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue16 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 27)
  · change (⟨279,true,(69449/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue17 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 28)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue18 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 127)
  · change (⟨379,true,(111483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue19 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 32)
  · change (⟨389,true,(83309/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue20 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 33)
  · change (⟨567,true,(49433/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue21 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 52)
  · change (⟨578,true,(29413/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue22 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 55)
  · change (⟨579,true,(105277/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue23 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 56)
  · change (⟨136,false,(9912/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue24 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 43)
  · change (⟨237,false,(58131/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue25 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 46)
  · change (⟨369,false,(126087/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmpValue26 ▸ (S.area_record (recordsRootppppmmpppm_sound S (scope_sound (earlier := pathRootppppmmpppm) (later := pathRootppppmmpppmp) (by decide +kernel) hp)) 50)

def stepsRootppppmmpppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [51,20,1],⟨37,false,(590359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [51,20,10],⟨17,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [35,5,13],⟨27,true,(7811/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [65,8,13],⟨357,false,(404359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [13,12,45],⟨67,true,(142433/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,46],⟨78,true,(75913/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,67,38,4,61],⟨26,true,(4731/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,0,21,4,58],⟨38,true,(183339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,72,21,10,51],⟨378,true,(129357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,44,4,62],⟨38,true,(36773/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,35,8,68],⟨25,true,(1457/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,69,26,10,66],⟨367,true,(21519/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [33,3,22,7,57],⟨129,true,(4609/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,75,19,8,61],⟨15,true,(31763/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [43,75,41,8,33,13,61],⟨59,true,(37783/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,19,13,16,10,17,50],⟨357,true,(35413/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [69,22,48,0,15,20,59],⟨79,true,(202147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,69,3,76,57],⟨167,true,(28593/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,78],⟨135,false,(125589/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [24,78,12],⟨16,true,(358443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,71,9],⟨23,true,(14031/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [35,75,13],⟨27,true,(19543/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [80,8,13],⟨37,true,(81913/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [80,20,25],⟨135,true,(341613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [76,20,82],⟨136,true,(314967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [73,20,27],⟨138,true,(86847/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,76],⟨237,true,(58719/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [43,80,47],⟨359,true,(89603/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,75,78,70,27,40],⟨578,true,(65663/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [50,17,75,78,81,28,41],⟨579,true,(115541/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,9,false⟩) [51,20,87,1,3,57],⟨79,false,(115437/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,6,true⟩) [51,20,87,1,9,89],⟨367,true,(25427/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,87,1,74,90],⟨378,true,(29763/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,9,false⟩) [51,20,87,1,11,22],⟨379,true,(11813/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [56,37,79,75,69,38,48],⟨567,true,(59969/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,2,false⟩) [65,80,13,8,85,86],⟨25,true,(11683/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [65,80,13,8,3,22,28],⟨159,true,(19457/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [57,98,81,87,6,32,42],⟨278,true,(111507/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,91,20,19,51,85],⟨37,false,(275823/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [61,96,38,31,85,86],⟨26,true,(94919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [61,96,38,31,17,88,25],⟨156,true,(135007/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [61,96,38,31,37,92,94],⟨569,true,(156131/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [63,48,98,96,0,84,3],⟨17,true,(57849/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [63,48,98,96,16,18,77],⟨127,true,(25747/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [63,48,98,96,88,105,101],⟨157,true,(28079/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,2,5,true⟩) [64,49,98,97,30,36,37],⟨257,true,(127113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,104,9],⟨23,true,(280919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [110,100,13],⟨27,true,(313577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [103,8,13],⟨357,false,(182823/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [13,12,99],⟨67,true,(152969/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [79,12,106],⟨69,true,(400263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,93],⟨78,true,(158663/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,108,20],⟨237,false,(36299/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [97,20,27],⟨138,true,(183423/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [31,38,96],⟨237,true,(62627/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [97,98,49],⟨389,true,(71989/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,101,17,22,83],⟨129,true,(3133/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,112,38,111,117],⟨26,true,(19039/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,108,38,16,117],⟨126,true,(144111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,41,117],⟨269,true,(13337/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,0,118,111,58],⟨38,true,(95251/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,125,118,87,51],⟨378,true,(156763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,120,111,62],⟨38,true,(19337/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,110,8,113],⟨25,true,(25823/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,9⟩)) [98,114,87,48,95],⟨367,true,(7213/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,128,108,8,117],⟨15,true,(160651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [98,128,41,8,33,13,117],⟨59,true,(154379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,108,13,16,87,17,50],⟨357,true,(147563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [114,22,48,0,115,20,59],⟨79,true,(218391/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,124,20,59],⟨279,true,(34729/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,119,28,32,62],⟨178,true,(32469/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,114,3,129,57],⟨167,true,(6031/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,130],⟨135,false,(626109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [105,130,12],⟨16,true,(194329/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,122,9],⟨23,true,(56239/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [110,128,13],⟨27,true,(64681/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [132,8,13],⟨37,true,(333563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [132,20,109],⟨135,true,(190479/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [129,20,136],⟨136,true,(8947/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [126,20,135],⟨138,true,(379639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [98,132,94],⟨359,true,(190617/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [98,129,48],⟨369,true,(35539/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,128,130,116,135,102],⟨578,true,(138699/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [50,17,128,130,133,28,134],⟨579,true,(58803/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,141,107,51],⟨17,false,(453197/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,6,true⟩) [51,20,141,107,9,143],⟨367,true,(72761/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,141,107,127,144],⟨378,true,(82191/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,9,false⟩) [51,20,141,107,11,22],⟨379,true,(59469/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [56,37,131,128,114,38,48],⟨567,true,(122897/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [103,132,13,8,3,22,28],⟨159,true,(19517/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [57,152,133,141,6,32,42],⟨278,true,(111841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [58,31,143,123,50,51],⟨16,false,(371807/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,5,true⟩) [59,150,136,20,17,30,34],⟨257,true,(64183/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [117,150,38,31,139,140],⟨26,true,(96813/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [117,150,38,31,17,142,109],⟨156,true,(146699/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [117,150,38,31,33,134],⟨269,true,(133373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [117,150,38,31,37,145,148],⟨569,true,(161291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,146,160,31,58,22],⟨136,false,(634241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,146,160,31,62],⟨369,false,(630311/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [163,48,152,150,0,138,3],⟨17,true,(47493/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [163,48,152,150,16,123,121],⟨127,true,(53193/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [163,48,152,150,142,159,154],⟨157,true,(148663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [51,20,164],⟨37,false,(109859/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,158,9],⟨23,true,(282813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [157,128,13],⟨27,true,(162329/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [167,8,13],⟨357,false,(72659/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [13,12,153],⟨67,true,(308897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [131,12,161],⟨69,true,(40867/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,147],⟨78,true,(324699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,165,20],⟨237,false,(143497/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [151,20,135],⟨138,true,(193629/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [31,38,150],⟨237,true,(165761/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [151,152,49],⟨389,true,(1176/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,154,17,22,137],⟨129,true,(6301/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,169,38,168,174],⟨26,true,(3937/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,165,38,16,174],⟨126,true,(146919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,134,174],⟨269,true,(16869/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,0,175,168,58],⟨38,true,(197853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,182,175,141,51],⟨378,true,(2621/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,177,168,62],⟨38,true,(49893/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,157,8,170],⟨25,true,(104281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,171,136,141,149],⟨367,true,(152167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,185,165,8,174],⟨15,true,(32763/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [152,185,134,8,33,13,174],⟨59,true,(156561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,165,13,16,141,17,50],⟨357,true,(149091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [171,22,48,0,172,20,162],⟨79,true,(220229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,181,20,162],⟨279,true,(17397/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,176,28,32,62],⟨178,true,(26497/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,171,3,186,57],⟨167,true,(121767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,187],⟨135,false,(124589/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [159,187,12],⟨16,true,(201757/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,179,9],⟨23,true,(11377/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [157,185,13],⟨27,true,(325647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [189,8,13],⟨37,true,(335091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [189,20,166],⟨135,true,(195377/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [186,20,193],⟨136,true,(183467/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [183,20,192],⟨138,true,(393229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,186],⟨237,true,(338167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [152,189,148],⟨359,true,(77127/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [152,186,48],⟨369,true,(72821/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,185,187,173,192,155],⟨578,true,(140209/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,198,164,51],⟨17,false,(451669/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,198,164,184,201],⟨378,true,(170873/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,9,false⟩) [51,20,198,164,11,22],⟨379,true,(59573/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [156,159,12,187,190,28,48],⟨579,true,(118099/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [56,37,188,185,171,38,48],⟨567,true,(7707/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [167,189,13,8,3,22,28],⟨159,true,(19521/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [57,208,190,198,6,32,42],⟨278,true,(111927/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [58,31,200,180,50,51],⟨16,false,(742523/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,202,20,165,51,196],⟨37,false,(271961/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [58,202,20,165,22,33],⟨379,true,(119567/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,5,true⟩) [162,186,193,20,17,30,34],⟨257,true,(128709/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [174,186,38,31,196,197],⟨26,true,(49423/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [174,186,38,31,17,199,166],⟨156,true,(75131/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [174,186,38,31,33,191],⟨269,true,(67497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [174,186,38,31,37,203,209],⟨569,true,(20359/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,204,219,31,58,22],⟨136,false,(9884/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,204,219,31,62],⟨369,false,(62869/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [222,48,215,186,0,195,3],⟨17,true,(120479/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [222,48,215,186,16,180,178],⟨127,true,(107007/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [222,48,215,186,199,218,211],⟨157,true,(18873/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,217,9],⟨23,true,(142423/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [216,185,13],⟨27,true,(32599/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [214,8,13],⟨357,false,(178961/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [13,12,210],⟨67,true,(4833/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [188,12,220],⟨69,true,(412433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,205],⟨78,true,(326209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,224,20],⟨237,false,(286373/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [207,20,192],⟨138,true,(198179/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [207,215,49],⟨389,true,(4793/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,211,17,22,194],⟨129,true,(126683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,227,38,226,232],⟨26,true,(6199/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,224,38,16,232],⟨126,true,(147439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,191,232],⟨269,true,(135287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,0,233,226,58],⟨38,true,(100847/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,239,233,198,51],⟨378,true,(172289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,234,226,62],⟨38,true,(12677/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,216,8,228],⟨25,true,(6621/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,229,193,198,206],⟨367,true,(77013/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,242,224,8,232],⟨15,true,(1029/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [215,242,191,8,33,13,232],⟨59,true,(78701/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,224,13,16,198,17,50],⟨357,true,(9339/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [229,22,48,0,230,20,221],⟨79,true,(692/3125)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,238,20,221],⟨279,true,(139591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,202,28,32,62],⟨178,true,(33357/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,229,3,243,57],⟨167,true,(122001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,244],⟨135,false,(15553/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [218,244,12],⟨16,true,(203951/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,236,9],⟨23,true,(4456/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [216,242,13],⟨27,true,(65529/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [246,8,13],⟨37,true,(5241/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [246,20,225],⟨135,true,(6147/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [243,20,250],⟨136,true,(369027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [240,20,249],⟨138,true,(398717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,243],⟨237,true,(170013/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [215,246,209],⟨359,true,(38709/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [215,243,48],⟨369,true,(366593/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,242,244,231,249,212],⟨578,true,(35157/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,255,223,51],⟨17,false,(56417/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,255,223,241,258],⟨378,true,(173459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [213,218,12,244,247,28,48],⟨579,true,(118991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [56,37,245,242,229,38,48],⟨567,true,(123371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [214,246,13,8,3,22,28],⟨159,true,(97651/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [57,215,247,255,6,32,42],⟨278,true,(55973/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [58,31,257,237,50,51],⟨16,false,(74227/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,259,20,224,51,253],⟨37,false,(542599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [58,259,20,224,22,33],⟨379,true,(119821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,5,true⟩) [221,243,250,20,17,30,34],⟨257,true,(16109/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [232,243,38,31,253,254],⟨26,true,(24877/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [232,243,38,31,17,256,225],⟨156,true,(75597/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [232,243,38,31,33,248],⟨269,true,(67677/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [232,243,38,31,37,260,265],⟨569,true,(16373/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,261,275,31,58,22],⟨136,false,(316103/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,261,275,31,62],⟨369,false,(62833/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [278,48,271,243,0,252,3],⟨17,true,(48401/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [278,48,271,243,16,237,235],⟨127,true,(21461/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [278,48,271,243,256,274,267],⟨157,true,(37909/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,273,9],⟨23,true,(71377/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [272,242,13],⟨27,true,(5122/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [270,8,13],⟨357,false,(356599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [13,12,266],⟨67,true,(309371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [245,12,276],⟨69,true,(103533/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,262],⟨78,true,(81657/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,280,20],⟨237,false,(11443/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [264,20,249],⟨138,true,(399887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [264,271,49],⟨389,true,(9657/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,267,17,22,251],⟨129,true,(63451/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,283,38,282,288],⟨26,true,(99691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,280,38,16,288],⟨126,true,(147689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,248,288],⟨269,true,(27099/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,0,289,282,58],⟨38,true,(101569/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,295,289,255,51],⟨378,true,(173937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,290,282,62],⟨38,true,(8163/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,272,8,284],⟨25,true,(106371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,285,250,255,263],⟨367,true,(9651/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,298,280,8,288],⟨15,true,(164979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [271,298,248,8,33,13,288],⟨59,true,(39443/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,280,13,16,255,17,50],⟨357,true,(29907/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [285,22,48,0,286,20,277],⟨79,true,(221831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,294,20,277],⟨279,true,(17463/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,259,28,32,62],⟨178,true,(33423/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,285,3,299,57],⟨167,true,(61023/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,300],⟨135,false,(621781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [274,300,12],⟨16,true,(409173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,292,9],⟨23,true,(285691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [272,298,13],⟨27,true,(328243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [302,8,13],⟨37,true,(67107/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [302,20,281],⟨135,true,(394171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [299,20,306],⟨136,true,(184731/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [296,20,305],⟨138,true,(400629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,299],⟨237,true,(5319/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [271,302,265],⟨359,true,(388347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [271,299,48],⟨369,true,(367237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,298,300,287,305,268],⟨578,true,(140741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,311,279,51],⟨17,false,(18049/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,311,279,297,314],⟨378,true,(17437/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [269,274,12,300,303,28,48],⟨579,true,(119241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [56,37,301,298,285,38,48],⟨567,true,(123379/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [270,302,13,8,3,22,28],⟨159,true,(48831/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [57,271,303,311,6,32,42],⟨278,true,(6997/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [58,31,313,293,50,51],⟨16,false,(371109/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,315,20,280,51,309],⟨37,false,(10839/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [58,315,20,280,22,33],⟨379,true,(59937/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,5,true⟩) [277,299,306,20,17,30,34],⟨257,true,(64453/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [288,299,38,31,309,310],⟨26,true,(99791/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [288,299,38,31,17,312,281],⟨156,true,(37871/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [288,299,38,31,33,304],⟨269,true,(67757/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [288,299,38,31,37,316,321],⟨569,true,(82063/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,317,331,31,58,22],⟨136,false,(316021/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,317,331,31,62],⟨369,false,(62817/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [334,48,327,299,0,308,3],⟨17,true,(30289/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [334,48,327,299,16,293,291],⟨127,true,(214827/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [334,48,327,299,312,330,323],⟨157,true,(15183/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,329,9],⟨23,true,(285791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [328,298,13],⟨27,true,(328277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [326,8,13],⟨357,false,(7119/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [13,12,322],⟨67,true,(309379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [301,12,332],⟨69,true,(207449/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,318],⟨78,true,(326741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,336,20],⟨237,false,(571933/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [320,20,305],⟨138,true,(200531/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [320,327,49],⟨389,true,(96811/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,323,17,22,307],⟨129,true,(126983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,339,38,338,344],⟨26,true,(99851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,336,38,16,344],⟨126,true,(147781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,304,344],⟨269,true,(27113/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,297,345,311,51],⟨378,true,(34907/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,346,338,62],⟨38,true,(51131/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,328,8,340],⟨25,true,(53287/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,341,306,311,319],⟨367,true,(154519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,353,336,8,344],⟨15,true,(16511/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [327,353,304,8,33,13,344],⟨59,true,(78951/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,336,13,16,311,17,50],⟨357,true,(5983/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [341,22,48,0,342,20,333],⟨79,true,(222003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,350,20,333],⟨279,true,(559/4000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,315,28,32,62],⟨178,true,(33437/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,341,3,354,57],⟨167,true,(61029/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,355],⟨135,false,(12433/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [330,355,12],⟨16,true,(204797/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,348,9],⟨23,true,(285851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [328,353,13],⟨27,true,(2053/6250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [357,8,13],⟨37,true,(13423/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [357,20,337],⟨135,true,(78881/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [354,20,361],⟨136,true,(369577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [351,20,360],⟨138,true,(401283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,354],⟨237,true,(340519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [327,357,321],⟨359,true,(38869/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [327,354,48],⟨369,true,(367393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,353,355,343,360,324],⟨578,true,(35193/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,366,335,51],⟨17,false,(90237/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,366,335,352,369],⟨378,true,(34937/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [325,330,12,355,358,28,48],⟨579,true,(119329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [56,37,356,353,341,38,48],⟨567,true,(6169/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [326,357,13,8,3,22,28],⟨159,true,(97667/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [57,327,358,366,6,32,42],⟨278,true,(55977/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [58,31,368,349,50,51],⟨16,false,(185551/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,370,20,336,51,364],⟨37,false,(135429/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [58,370,20,336,22,33],⟨379,true,(7493/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,5,true⟩) [333,354,361,20,17,30,34],⟨257,true,(128919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [344,354,38,31,364,365],⟨26,true,(49947/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [344,354,38,31,17,367,337],⟨156,true,(18947/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [344,354,38,31,33,359],⟨269,true,(135573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [344,354,38,31,37,371,376],⟨569,true,(164249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,372,386,31,58,22],⟨136,false,(631981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,372,386,31,62],⟨369,false,(628111/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [389,48,382,354,0,363,3],⟨17,true,(121207/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [389,48,382,354,16,349,347],⟨127,true,(107453/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [389,48,382,354,367,385,378],⟨157,true,(37973/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,384,9],⟨23,true,(142947/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [383,353,13],⟨27,true,(328493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [381,8,13],⟨357,false,(88929/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [13,12,377],⟨67,true,(15469/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [356,12,387],⟨69,true,(415151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,373],⟨78,true,(81693/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,391,20],⟨237,false,(285927/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [375,20,360],⟨138,true,(401433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [375,382,49],⟨389,true,(387573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,378,17,22,362],⟨129,true,(15877/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,394,38,393,399],⟨26,true,(99917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,391,38,16,399],⟨126,true,(73907/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,359,399],⟨269,true,(135591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,352,400,366,51],⟨378,true,(87371/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,401,393,62],⟨38,true,(5117/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,383,8,395],⟨25,true,(13331/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,396,361,366,374],⟨367,true,(19319/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,408,391,8,399],⟨15,true,(82579/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [382,408,359,8,33,13,399],⟨59,true,(3159/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,391,13,16,366,17,50],⟨357,true,(149589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [396,22,48,0,397,20,388],⟨79,true,(111031/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,405,20,388],⟨279,true,(17471/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,370,28,32,62],⟨178,true,(66881/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,396,3,409,57],⟨167,true,(122061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,410],⟨135,false,(310801/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [385,410,12],⟨16,true,(204867/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,403,9],⟨23,true,(285917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [383,408,13],⟨27,true,(328567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [412,8,13],⟨37,true,(335589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [412,20,392],⟨135,true,(394481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [409,20,416],⟨136,true,(369613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [406,20,415],⟨138,true,(12547/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,409],⟨237,true,(42569/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [382,412,376],⟨359,true,(194403/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [382,409,48],⟨369,true,(4593/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,408,410,398,415,379],⟨578,true,(140781/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,421,390,51],⟨17,false,(451171/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,421,390,407,424],⟨378,true,(21849/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [380,385,12,410,413,28,48],⟨579,true,(119357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [381,412,13,8,3,22,28],⟨159,true,(97669/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [57,382,413,421,6,32,42],⟨278,true,(22391/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [58,31,423,404,50,51],⟨16,false,(3711/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,425,20,391,51,419],⟨37,false,(54163/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [58,425,20,391,22,33],⟨379,true,(119893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,5,true⟩) [388,409,416,20,17,30,34],⟨257,true,(32231/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [399,409,38,31,419,420],⟨26,true,(24983/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [399,409,38,31,17,422,392],⟨156,true,(151607/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [399,409,38,31,33,414],⟨269,true,(67797/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [399,409,38,31,37,426,431],⟨569,true,(16429/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,427,440,31,58,22],⟨136,false,(15799/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,427,440,31,62],⟨369,false,(62809/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [443,48,436,409,0,418,3],⟨17,true,(15153/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [443,48,436,409,16,404,402],⟨127,true,(107469/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [443,48,436,409,422,439,432],⟨157,true,(151913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,438,9],⟨23,true,(71483/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [437,408,13],⟨27,true,(82143/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [435,8,13],⟨357,false,(35563/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [411,12,441],⟨69,true,(10381/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,428],⟨78,true,(326781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,445,20],⟨237,false,(285911/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [430,20,415],⟨138,true,(200777/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [430,436,49],⟨389,true,(77537/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,432,17,22,417],⟨129,true,(31757/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,448,38,447,452],⟨26,true,(99941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,445,38,16,452],⟨126,true,(147827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,414,452],⟨269,true,(67801/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,407,453,421,51],⟨378,true,(174811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,454,447,62],⟨38,true,(40947/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,437,8,449],⟨25,true,(4267/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,396,416,421,429],⟨367,true,(154563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,461,445,8,452],⟨15,true,(165177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [436,461,414,8,33,13,452],⟨59,true,(9873/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,445,13,16,421,17,50],⟨357,true,(29919/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [396,22,48,0,450,20,442],⟨79,true,(111041/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,458,20,442],⟨279,true,(69887/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,425,28,32,62],⟨178,true,(133767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,396,3,462,57],⟨167,true,(61031/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,463],⟨135,false,(621583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [439,463,12],⟨16,true,(51223/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,456,9],⟨23,true,(285941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [437,461,13],⟨27,true,(328599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [465,8,13],⟨37,true,(67119/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [465,20,446],⟨135,true,(98627/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [462,20,469],⟨136,true,(2957/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [459,20,468],⟨138,true,(200789/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,462],⟨237,true,(340563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [436,465,431],⟨359,true,(77769/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [436,462,48],⟨369,true,(11483/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,461,463,451,468,433],⟨578,true,(8799/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,474,444,51],⟨17,false,(90233/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,474,444,460,477],⟨378,true,(174829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [434,439,12,463,466,28,48],⟨579,true,(119367/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [435,465,13,8,3,22,28],⟨159,true,(9767/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [57,436,466,474,6,32,42],⟨278,true,(27989/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [58,31,476,457,50,51],⟨16,false,(371099/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,478,20,445,51,472],⟨37,false,(108319/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [58,478,20,445,22,33],⟨379,true,(59947/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,5,true⟩) [442,462,469,20,17,30,34],⟨257,true,(5157/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [452,462,38,31,472,473],⟨26,true,(99947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [452,462,38,31,17,475,446],⟨156,true,(75809/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [452,462,38,31,33,467],⟨269,true,(135603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [452,462,38,31,37,479,484],⟨569,true,(32861/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,480,493,31,58,22],⟨136,false,(12639/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,480,493,31,62],⟨369,false,(628081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [496,48,489,462,0,471,3],⟨17,true,(12123/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [496,48,489,462,16,457,455],⟨127,true,(214949/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [496,48,489,462,475,492,485],⟨157,true,(1899/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,491,9],⟨23,true,(285947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [490,461,13],⟨27,true,(1643/5000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [488,8,13],⟨357,false,(71119/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [464,12,494],⟨69,true,(415273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,481],⟨78,true,(5106/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,498,20],⟨237,false,(571811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [483,20,468],⟨138,true,(100399/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [483,489,49],⟨389,true,(387723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,485,17,22,470],⟨129,true,(127033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,501,38,500,505],⟨26,true,(1999/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,498,38,16,505],⟨126,true,(18479/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,467,505],⟨269,true,(27121/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,460,506,474,51],⟨378,true,(43709/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,507,500,62],⟨38,true,(102377/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,490,8,502],⟨25,true,(53343/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,396,469,474,482],⟨367,true,(19321/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,514,498,8,505],⟨15,true,(2581/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,498,13,16,474,17,50],⟨357,true,(149597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [396,22,48,0,503,20,495],⟨79,true,(222091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,511,20,495],⟨279,true,(2184/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,478,28,32,62],⟨178,true,(16721/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,516],⟨135,false,(77697/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [492,516,12],⟨16,true,(204901/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,509,9],⟨23,true,(5719/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [490,514,13],⟨27,true,(328611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [517,8,13],⟨37,true,(335597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [517,20,499],⟨135,true,(394517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [515,20,469],⟨136,true,(36963/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [512,20,520],⟨138,true,(100401/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,515],⟨237,true,(42571/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [489,515,48],⟨369,true,(183731/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,514,516,504,520,486],⟨578,true,(70393/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,525,497,51],⟨17,false,(451163/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,525,497,513,528],⟨378,true,(87421/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [487,492,12,516,518,28,48],⟨579,true,(119371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [58,31,527,510,50,51],⟨16,false,(742197/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,529,20,498,51,523],⟨37,false,(541583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [58,529,20,498,22,33],⟨379,true,(23979/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,5,true⟩) [495,515,469,20,17,30,34],⟨257,true,(64463/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [505,515,38,31,523,524],⟨26,true,(6247/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [505,515,38,31,17,526,499],⟨156,true,(151621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [505,515,38,31,33,519],⟨269,true,(67803/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,530,541,31,58,22],⟨136,false,(631947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,530,541,31,62],⟨369,false,(314039/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [543,48,537,515,0,522,3],⟨17,true,(48493/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [543,48,537,515,16,510,508],⟨127,true,(107477/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [543,48,537,515,526,540,485],⟨157,true,(151923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,539,9],⟨23,true,(4468/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [538,514,13],⟨27,true,(82153/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [536,8,13],⟨357,false,(355583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,531],⟨78,true,(163393/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,545,20],⟨237,false,(285903/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [517,20,546],⟨135,true,(9863/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [533,20,520],⟨138,true,(40161/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [537,517,534],⟨359,true,(388863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [533,537,49],⟨389,true,(387737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,485,17,22,521],⟨129,true,(63517/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,548,38,547,551],⟨26,true,(49977/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,545,38,16,551],⟨126,true,(73917/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [33,38,31,519,551],⟨269,true,(135607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,513,553,525,51],⟨378,true,(43711/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,555,547,62],⟨38,true,(204761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,538,8,549],⟨25,true,(106689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,396,469,525,532],⟨367,true,(154569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,562,545,8,551],⟨15,true,(82593/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [537,562,519,8,33,13,551],⟨59,true,(157977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,559,20,542],⟨279,true,(139777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [49,16,29,529,28,32,62],⟨178,true,(133769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [0,48,22,396,3,563,57],⟨167,true,(122063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [8,51,564],⟨135,false,(310787/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [540,564,12],⟨16,true,(409807/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,557,9],⟨23,true,(142977/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [538,562,13],⟨27,true,(65723/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [560,20,567],⟨138,true,(401613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,563],⟨237,true,(340569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [62,31,559],⟨369,false,(628077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [537,563,48],⟨369,true,(45933/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,525,544,561,573],⟨378,true,(87423/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [536,517,13,8,3,22,28],⟨159,true,(97671/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,574,20,545,51,571],⟨37,false,(270789/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [551,563,38,31,571,572],⟨26,true,(19991/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [551,563,38,31,17,552,546],⟨156,true,(151623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [551,563,38,31,37,554,534],⟨569,true,(164311/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,576,559,31,58,22],⟨136,false,(315973/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [575,48,537,563,0,570,3],⟨17,true,(121233/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [575,48,537,563,16,558,556],⟨127,true,(42991/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [575,48,537,563,552,581,578],⟨157,true,(37981/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [31,580,9],⟨23,true,(57191/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [579,8,13],⟨357,false,(177789/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [565,12,582],⟨69,true,(51911/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,585,20],⟨237,false,(114361/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [577,20,567],⟨138,true,(80323/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [577,537,49],⟨389,true,(387741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,578,17,22,569],⟨129,true,(31759/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,585,38,16,590],⟨126,true,(29567/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,7,8⟩)) [20,561,591,525,51],⟨378,true,(174847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,8,9⟩)) [32,11,592,587,62],⟨38,true,(51191/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,538,8,588],⟨25,true,(106691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [20,396,568,525,532],⟨367,true,(15457/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,597,585,8,590],⟨15,true,(165187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [537,597,566,8,33,13,590],⟨59,true,(78989/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,585,13,16,525,17,50],⟨357,true,(74799/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [396,22,48,0,589,20,583],⟨79,true,(111047/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [38,22,48,16,559,20,583],⟨279,true,(69889/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [581,599,12],⟨16,true,(40981/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [538,597,13],⟨27,true,(328617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [601,8,13],⟨37,true,(167799/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [601,20,586],⟨135,true,(197261/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [598,20,568],⟨136,true,(369633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [595,20,567],⟨138,true,(25101/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,38,598],⟨237,true,(34057/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [537,601,534],⟨359,true,(6076/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [537,598,48],⟨369,true,(73493/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [50,17,597,599,550,567,486],⟨578,true,(140787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [51,20,606,584,51],⟨17,false,(225581/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,9,false⟩) [51,20,606,584,3,57],⟨79,false,(113079/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,1,9,false⟩) [51,20,606,584,53,60],⟨179,false,(139441/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,3,8,true⟩) [51,20,606,584,596,609],⟨378,true,(2732/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [535,581,12,599,602,28,48],⟨579,true,(29843/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [590,598,38,31,33,603],⟨269,true,(16951/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [590,598,38,31,37,611,618],⟨569,true,(20539/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [62,612,619,31,58,22],⟨136,false,(126389/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [62,612,619,31,62],⟨369,false,(157019/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [622,48,537,598,0,604,3],⟨17,true,(242467/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [622,48,537,598,16,594,593],⟨127,true,(214957/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [622,48,537,598,607,581,578],⟨157,true,(6077/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [600,12,620],⟨69,true,(41529/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [13,14,613],⟨78,true,(326787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [58,624,20],⟨237,false,(571803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [601,20,625],⟨135,true,(394523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [617,20,567],⟨138,true,(401617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [537,601,618],⟨359,true,(77773/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [617,537,49],⟨389,true,(387743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [31,605,38,587,628],⟨26,true,(24989/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [16,13,20,597,624,8,628],⟨15,true,(41297/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [537,597,603,8,33,13,628],⟨59,true,(157979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 6 7 9)) [396,22,48,0,626,20,621],⟨79,true,(44419/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [629,8,51],⟨15,false,(392237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [31,633,9],⟨23,true,(71489/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [635,12,620],⟨69,true,(415291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,2,true⟩) [51,629,8,634,50,54],⟨25,false,(426737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [58,610,20,624,51,638],⟨37,false,(21663/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [628,598,38,31,55,641],⟨67,false,(554923/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [628,598,38,31,17,629,625],⟨156,true,(18953/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [643,634,12],⟨16,true,(102453/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [641,8,13],⟨357,false,(14223/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [30,13,538,8,645],⟨25,true,(26673/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [17,646,634],⟨12,true,(4561/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [538,646,13],⟨27,true,(164309/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,7,true⟩) [641,601,13,8,55,610],⟨257,false,(197897/500000)⟩⟩]

def recordsRootppppmmpppmp : Array Endpoint := recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 585

private theorem areaRootppppmmpppmpSlice0 :
    runArea tableRootppppmmpppmp (seedRecords seedsRootppppmmpppmp) ((stepsRootppppmmpppmp.drop 0).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 12) := by decide +kernel

private theorem areaRootppppmmpppmpSlice1 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 12) ((stepsRootppppmmpppmp.drop 12).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 24) := by decide +kernel

private theorem areaRootppppmmpppmpSlice2 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 24) ((stepsRootppppmmpppmp.drop 24).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 36) := by decide +kernel

private theorem areaRootppppmmpppmpSlice3 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 36) ((stepsRootppppmmpppmp.drop 36).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 48) := by decide +kernel

private theorem areaRootppppmmpppmpSlice4 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 48) ((stepsRootppppmmpppmp.drop 48).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 60) := by decide +kernel

private theorem areaRootppppmmpppmpSlice5 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 60) ((stepsRootppppmmpppmp.drop 60).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 72) := by decide +kernel

private theorem areaRootppppmmpppmpSlice6 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 72) ((stepsRootppppmmpppmp.drop 72).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 84) := by decide +kernel

private theorem areaRootppppmmpppmpSlice7 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 84) ((stepsRootppppmmpppmp.drop 84).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 96) := by decide +kernel

private theorem areaRootppppmmpppmpSlice8 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 96) ((stepsRootppppmmpppmp.drop 96).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 108) := by decide +kernel

private theorem areaRootppppmmpppmpSlice9 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 108) ((stepsRootppppmmpppmp.drop 108).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 120) := by decide +kernel

private theorem areaRootppppmmpppmpSlice10 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 120) ((stepsRootppppmmpppmp.drop 120).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 132) := by decide +kernel

private theorem areaRootppppmmpppmpSlice11 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 132) ((stepsRootppppmmpppmp.drop 132).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 144) := by decide +kernel

private theorem areaRootppppmmpppmpSlice12 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 144) ((stepsRootppppmmpppmp.drop 144).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 156) := by decide +kernel

private theorem areaRootppppmmpppmpSlice13 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 156) ((stepsRootppppmmpppmp.drop 156).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 168) := by decide +kernel

private theorem areaRootppppmmpppmpSlice14 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 168) ((stepsRootppppmmpppmp.drop 168).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 180) := by decide +kernel

private theorem areaRootppppmmpppmpSlice15 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 180) ((stepsRootppppmmpppmp.drop 180).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 192) := by decide +kernel

private theorem areaRootppppmmpppmpSlice16 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 192) ((stepsRootppppmmpppmp.drop 192).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 204) := by decide +kernel

private theorem areaRootppppmmpppmpSlice17 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 204) ((stepsRootppppmmpppmp.drop 204).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 216) := by decide +kernel

private theorem areaRootppppmmpppmpSlice18 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 216) ((stepsRootppppmmpppmp.drop 216).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 228) := by decide +kernel

private theorem areaRootppppmmpppmpSlice19 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 228) ((stepsRootppppmmpppmp.drop 228).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 240) := by decide +kernel

private theorem areaRootppppmmpppmpSlice20 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 240) ((stepsRootppppmmpppmp.drop 240).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 252) := by decide +kernel

private theorem areaRootppppmmpppmpSlice21 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 252) ((stepsRootppppmmpppmp.drop 252).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 264) := by decide +kernel

private theorem areaRootppppmmpppmpSlice22 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 264) ((stepsRootppppmmpppmp.drop 264).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 276) := by decide +kernel

private theorem areaRootppppmmpppmpSlice23 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 276) ((stepsRootppppmmpppmp.drop 276).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 288) := by decide +kernel

private theorem areaRootppppmmpppmpSlice24 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 288) ((stepsRootppppmmpppmp.drop 288).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 300) := by decide +kernel

private theorem areaRootppppmmpppmpSlice25 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 300) ((stepsRootppppmmpppmp.drop 300).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 312) := by decide +kernel

private theorem areaRootppppmmpppmpSlice26 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 312) ((stepsRootppppmmpppmp.drop 312).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 324) := by decide +kernel

private theorem areaRootppppmmpppmpSlice27 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 324) ((stepsRootppppmmpppmp.drop 324).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 336) := by decide +kernel

private theorem areaRootppppmmpppmpSlice28 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 336) ((stepsRootppppmmpppmp.drop 336).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 348) := by decide +kernel

private theorem areaRootppppmmpppmpSlice29 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 348) ((stepsRootppppmmpppmp.drop 348).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 360) := by decide +kernel

private theorem areaRootppppmmpppmpSlice30 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 360) ((stepsRootppppmmpppmp.drop 360).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 372) := by decide +kernel

private theorem areaRootppppmmpppmpSlice31 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 372) ((stepsRootppppmmpppmp.drop 372).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 384) := by decide +kernel

private theorem areaRootppppmmpppmpSlice32 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 384) ((stepsRootppppmmpppmp.drop 384).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 396) := by decide +kernel

private theorem areaRootppppmmpppmpSlice33 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 396) ((stepsRootppppmmpppmp.drop 396).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 408) := by decide +kernel

private theorem areaRootppppmmpppmpSlice34 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 408) ((stepsRootppppmmpppmp.drop 408).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 420) := by decide +kernel

private theorem areaRootppppmmpppmpSlice35 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 420) ((stepsRootppppmmpppmp.drop 420).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 432) := by decide +kernel

private theorem areaRootppppmmpppmpSlice36 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 432) ((stepsRootppppmmpppmp.drop 432).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 444) := by decide +kernel

private theorem areaRootppppmmpppmpSlice37 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 444) ((stepsRootppppmmpppmp.drop 444).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 456) := by decide +kernel

private theorem areaRootppppmmpppmpSlice38 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 456) ((stepsRootppppmmpppmp.drop 456).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 468) := by decide +kernel

private theorem areaRootppppmmpppmpSlice39 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 468) ((stepsRootppppmmpppmp.drop 468).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 480) := by decide +kernel

private theorem areaRootppppmmpppmpSlice40 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 480) ((stepsRootppppmmpppmp.drop 480).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 492) := by decide +kernel

private theorem areaRootppppmmpppmpSlice41 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 492) ((stepsRootppppmmpppmp.drop 492).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 504) := by decide +kernel

private theorem areaRootppppmmpppmpSlice42 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 504) ((stepsRootppppmmpppmp.drop 504).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 516) := by decide +kernel

private theorem areaRootppppmmpppmpSlice43 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 516) ((stepsRootppppmmpppmp.drop 516).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 528) := by decide +kernel

private theorem areaRootppppmmpppmpSlice44 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 528) ((stepsRootppppmmpppmp.drop 528).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 540) := by decide +kernel

private theorem areaRootppppmmpppmpSlice45 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 540) ((stepsRootppppmmpppmp.drop 540).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 552) := by decide +kernel

private theorem areaRootppppmmpppmpSlice46 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 552) ((stepsRootppppmmpppmp.drop 552).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 564) := by decide +kernel

private theorem areaRootppppmmpppmpSlice47 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 564) ((stepsRootppppmmpppmp.drop 564).take 12) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 576) := by decide +kernel

private theorem areaRootppppmmpppmpSlice48 :
    runArea tableRootppppmmpppmp (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 576) ((stepsRootppppmmpppmp.drop 576).take 9) =
      some (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 585) := by decide +kernel

theorem recordsRootppppmmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmp) : RecordsHold A recordsRootppppmmpppmp := by
  have hsigns := signsRootppppmmpppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpppmp_sound S hp) (ancestorsRootppppmmpppmp_sound S hp) seedsRootppppmmpppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 12) :=
    S.run_area hsigns hbase areaRootppppmmpppmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 24) :=
    S.run_area hsigns h0 areaRootppppmmpppmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 36) :=
    S.run_area hsigns h1 areaRootppppmmpppmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 48) :=
    S.run_area hsigns h2 areaRootppppmmpppmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 60) :=
    S.run_area hsigns h3 areaRootppppmmpppmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 72) :=
    S.run_area hsigns h4 areaRootppppmmpppmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 84) :=
    S.run_area hsigns h5 areaRootppppmmpppmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 96) :=
    S.run_area hsigns h6 areaRootppppmmpppmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 108) :=
    S.run_area hsigns h7 areaRootppppmmpppmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 120) :=
    S.run_area hsigns h8 areaRootppppmmpppmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 132) :=
    S.run_area hsigns h9 areaRootppppmmpppmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 144) :=
    S.run_area hsigns h10 areaRootppppmmpppmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 156) :=
    S.run_area hsigns h11 areaRootppppmmpppmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 168) :=
    S.run_area hsigns h12 areaRootppppmmpppmpSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 180) :=
    S.run_area hsigns h13 areaRootppppmmpppmpSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 192) :=
    S.run_area hsigns h14 areaRootppppmmpppmpSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 204) :=
    S.run_area hsigns h15 areaRootppppmmpppmpSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 216) :=
    S.run_area hsigns h16 areaRootppppmmpppmpSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 228) :=
    S.run_area hsigns h17 areaRootppppmmpppmpSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 240) :=
    S.run_area hsigns h18 areaRootppppmmpppmpSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 252) :=
    S.run_area hsigns h19 areaRootppppmmpppmpSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 264) :=
    S.run_area hsigns h20 areaRootppppmmpppmpSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 276) :=
    S.run_area hsigns h21 areaRootppppmmpppmpSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 288) :=
    S.run_area hsigns h22 areaRootppppmmpppmpSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 300) :=
    S.run_area hsigns h23 areaRootppppmmpppmpSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 312) :=
    S.run_area hsigns h24 areaRootppppmmpppmpSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 324) :=
    S.run_area hsigns h25 areaRootppppmmpppmpSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 336) :=
    S.run_area hsigns h26 areaRootppppmmpppmpSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 348) :=
    S.run_area hsigns h27 areaRootppppmmpppmpSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 360) :=
    S.run_area hsigns h28 areaRootppppmmpppmpSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 372) :=
    S.run_area hsigns h29 areaRootppppmmpppmpSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 384) :=
    S.run_area hsigns h30 areaRootppppmmpppmpSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 396) :=
    S.run_area hsigns h31 areaRootppppmmpppmpSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 408) :=
    S.run_area hsigns h32 areaRootppppmmpppmpSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 420) :=
    S.run_area hsigns h33 areaRootppppmmpppmpSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 432) :=
    S.run_area hsigns h34 areaRootppppmmpppmpSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 444) :=
    S.run_area hsigns h35 areaRootppppmmpppmpSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 456) :=
    S.run_area hsigns h36 areaRootppppmmpppmpSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 468) :=
    S.run_area hsigns h37 areaRootppppmmpppmpSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 480) :=
    S.run_area hsigns h38 areaRootppppmmpppmpSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 492) :=
    S.run_area hsigns h39 areaRootppppmmpppmpSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 504) :=
    S.run_area hsigns h40 areaRootppppmmpppmpSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 516) :=
    S.run_area hsigns h41 areaRootppppmmpppmpSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 528) :=
    S.run_area hsigns h42 areaRootppppmmpppmpSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 540) :=
    S.run_area hsigns h43 areaRootppppmmpppmpSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 552) :=
    S.run_area hsigns h44 areaRootppppmmpppmpSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 564) :=
    S.run_area hsigns h45 areaRootppppmmpppmpSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 576) :=
    S.run_area hsigns h46 areaRootppppmmpppmpSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootppppmmpppmp stepsRootppppmmpppmp 585) :=
    S.run_area hsigns h47 areaRootppppmmpppmpSlice48
  exact h48

def factorsRootppppmmpppmp : List PhysicalFactor := [
   ⟨.quadArea (1,0,6,7) false (.original (.scalar 535)) [5] 644 623 568 396,[((-1888192547/50000000000),[]),((-551847/1000000),[0,6]),((742197/1000000),[0,8]),((551847/1000000),[6,9]),((-551847/1000000),[7,8])]⟩,
   ⟨.quadArea (1,0,8,7) false (.original (.scalar 52)) [5] 2 623 567 627,[((-43713970203/1000000000000),[]),((10997/12500),[0,8]),((-284627/500000),[0,10]),((-284627/500000),[8,11]),((284627/500000),[9,10])]⟩,
   ⟨.quadArea (6,7,9,0) true (.original (.scalar 642)) [5] 48 396 639 636,[((-1438617/50000000),[]),((2931/125000),[6,9]),((-2931/125000),[6,13]),((-2931/125000),[7,8]),((2931/125000),[7,12]),((554923/1000000),[8,13]),((-554923/1000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),5,0,1,false⟩,51,629,634,8,0,51,0⟩,[((2496857853/12500000000),[]),((41297/250000),[0]),((-10997/12500),[0,4])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),7,0,1,false⟩,51,20,623,606,0,51,0⟩,[((459003783/2500000000),[]),((242467/1000000),[0]),((-10997/12500),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,641,601,13,8,0,0,623⟩,[((-93/1000),[0]),((21663/40000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.endpoint (0,1,7) false 614,[((225581/500000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 637,[((392237/1000000),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (0,7,9) true 615,[((113079/250000),[]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,3,9) true 33,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 31,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 603,[((-69889/500000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 38,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 39,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 619,[((-16951/125000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,8,9) false 632,[((-387743/1000000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,9) false 631,[((-77773/200000),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,9) false 612,[((-73493/200000),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (1,2,5) false 17,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 20,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 630,[((-401617/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,5) false 629,[((-394523/1000000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 608,[((-369633/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 23,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 28,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 568,[((-122063/1000000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,2,7) true 648,[((-164309/500000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,7) true 606,[((-167799/500000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 8,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,3) false 0,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 623,[((-242467/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 634,[((-41297/250000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 644,[((-102453/250000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 13,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 396,[((-15469/50000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (7,8,9) false 49,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (6,7,9) true 48,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (7,5,2,8,3) true false (.original (.scalar 645)),[((-1023/1000),[2,4]),((26697/40000),[2,8]),((14223/40000),[2,10]),((1023/1000),[4,11]),((1023/1000),[5]),((-1023/1000),[5,10]),((-26697/40000),[8,11]),((-26697/40000),[9]),((26697/40000),[9,10]),((-14223/40000),[11])]⟩,
   ⟨.pentagon (2,7,9,1,5) true false (.original (.scalar 649)),[((-313603/500000),[0,1]),((-197897/500000),[0,4]),((1023/1000),[0,8]),((313603/500000),[1,5]),((1023/1000),[4,9]),((-1023/1000),[5,8])]⟩,
   ⟨.pentagon (2,8,3,5,0) true true (.original (.scalar 640)),[((-1023/1000),[1,5]),((426737/1000000),[1,11]),((-1023/1000),[4,11]),((1023/1000),[5,10])]⟩,
   ⟨.pentagon (0,2,6,7,9) true true (.original (.scalar 615)),[((1023/1000),[1,9]),((-142671/250000),[1,13])]⟩,
   ⟨.pentagon (6,7,9,1,0) true false (.original (.scalar 642)),[((-468077/1000000),[0,6]),((1023/1000),[0,8])]⟩,
   ⟨.pentagon (9,1,0,6,7) true false (.original (.scalar 616)),[((-1023/1000),[0,6]),((1023/1000),[0,8]),((139441/500000),[6,9]),((372059/500000),[6,13]),((-139441/500000),[7,8]),((-372059/500000),[7,12]),((-372059/500000),[8,13]),((372059/500000),[9,12])]⟩,
   ⟨.relation (.quad (0,8,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.relation (.quad (1,2,8,4) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,3]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.quadSupport (1,0,2,7) false (.original (.scalar 50)) [5] (.opposite [] [5] (149/20)),[((-13857/20000),[0,1]),((9671190683/12500000000),[0,8]),((13857/20000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),642,644⟩,[((-56853526119/250000000000),[]),((-468077/1000000),[0,6]),((1023/1000),[0,8]),((102453/250000),[6,9]),((-102453/250000),[7,8])]⟩]

def polynomialsRootppppmmpppmp : List Polynomial := factorsRootppppmmpppmp.map PhysicalFactor.polynomial

theorem factorsRootppppmmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmp) : ∀ p ∈ polynomialsRootppppmmpppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmpppmp_sound S hp) (signsRootppppmmpppmp_sound S hp) (recordsRootppppmmpppmp_sound S hp)
  decide +kernel

def midRootppppmmpppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395423/1000000),(10993/12500)),((108107/1000000),(617011/1000000)),((142911/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(174633/250000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmpppmp : Box := [((347/500),(10997/12500)),((431109/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((409631/1000000),(10993/12500)),((228193/1000000),(20597/40000)),((198367/1000000),(485237/1000000)),((241523/500000),(171459/200000)),((37733/200000),(510127/1000000)),((328903/1000000),(1801/3125)),((121867/250000),(19669/25000)),((356243/500000),1),((105749/1000000),(478143/1000000)),((10571/100000),(57781/200000)),((83653/100000),1)]

def cutsRootppppmmpppmp : List Cut := [
   ⟨30,0,true,(347/500)⟩,
   ⟨15,11,false,(484841/1000000)⟩,
   ⟨20,11,false,(478143/1000000)⟩,
   ⟨23,3,true,(409631/1000000)⟩,
   ⟨23,13,true,(83653/100000)⟩,
   ⟨32,4,true,(46941/250000)⟩,
   ⟨7,4,false,(565183/1000000)⟩,
   ⟨18,5,false,(586179/1000000)⟩,
   ⟨33,6,true,(232911/500000)⟩,
   ⟨26,9,true,(373667/1000000)⟩,
   ⟨6,8,false,(65009/100000)⟩,
   ⟨35,6,true,(58543/125000)⟩,
   ⟨35,9,true,(42981/100000)⟩,
   ⟨29,5,true,(179699/1000000)⟩,
   ⟨34,4,true,(47437/250000)⟩,
   ⟨16,5,false,(55387/100000)⟩,
   ⟨17,7,false,(540341/1000000)⟩,
   ⟨22,7,false,(510127/1000000)⟩,
   ⟨21,5,false,(485237/1000000)⟩,
   ⟨28,9,true,(480229/1000000)⟩,
   ⟨52,8,true,(32731/100000)⟩,
   ⟨3,4,false,(20597/40000)⟩,
   ⟨4,8,false,(1801/3125)⟩,
   ⟨5,4,true,(227927/1000000)⟩,
   ⟨18,1,true,(419279/1000000)⟩,
   ⟨35,6,true,(471721/1000000)⟩,
   ⟨12,6,true,(477853/1000000)⟩,
   ⟨29,5,true,(39649/200000)⟩,
   ⟨28,9,true,(486733/1000000)⟩,
   ⟨52,8,true,(328343/1000000)⟩,
   ⟨5,4,true,(28513/125000)⟩,
   ⟨9,12,false,(145259/500000)⟩,
   ⟨18,1,true,(430917/1000000)⟩,
   ⟨12,6,true,(96523/200000)⟩,
   ⟨29,5,true,(99163/500000)⟩,
   ⟨28,9,true,(48721/100000)⟩,
   ⟨52,8,true,(16443/50000)⟩,
   ⟨5,4,true,(228193/1000000)⟩,
   ⟨9,12,false,(288927/1000000)⟩,
   ⟨18,1,true,(431083/1000000)⟩,
   ⟨12,6,true,(7547/15625)⟩,
   ⟨29,5,true,(198367/1000000)⟩,
   ⟨28,9,true,(60931/125000)⟩,
   ⟨52,8,true,(328903/1000000)⟩,
   ⟨9,12,false,(57781/200000)⟩,
   ⟨18,1,true,(431109/1000000)⟩,
   ⟨12,6,true,(241523/500000)⟩,
   ⟨28,9,true,(121867/250000)⟩]

theorem midRootppppmmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmp) : midRootppppmmpppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmpppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmpppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmp) : boxRootppppmmpppmp.Holds x := by
  have hb := midRootppppmmpppmp_sound S hp
  have hf := factorsRootppppmmpppmp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((419279/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((409631/1000000),(10993/12500)),((28513/125000),(20597/40000)),((39649/200000),(485237/1000000)),((477853/1000000),(171459/200000)),((37733/200000),(510127/1000000)),((328343/1000000),(1801/3125)),((486733/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(478143/1000000)),((10571/100000),(145259/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmpppmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(10997/12500)),((431109/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((409631/1000000),(10993/12500)),((228193/1000000),(20597/40000)),((198367/1000000),(485237/1000000)),((241523/500000),(171459/200000)),((37733/200000),(510127/1000000)),((328903/1000000),(1801/3125)),((121867/250000),(19669/25000)),((356243/500000),1),((105749/1000000),(478143/1000000)),((10571/100000),(57781/200000)),((83653/100000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmmpppmp.drop 32).take 16) (by decide +kernel)
  exact b1

def combinationRootppppmmpppmp : Combination := ⟨[.coordinate 7 true,.coordinate 10 false,.coordinate 11 true,.physical 39,.coordinate 0 false,.coordinate 0 true,.coordinate 8 true,.coordinate 13 false,.coordinate 12 true,.coordinate 1 true,.coordinate 9 false,.physical 40,.coordinate 8 false,.coordinate 2 true,.coordinate 1 false,.coordinate 4 false,.coordinate 6 false,.coordinate 4 true,.coordinate 5 true,.coordinate 6 true,.coordinate 2 false,.coordinate 9 true,.coordinate 11 false,.coordinate 12 false,.physical 38,.coordinate 10 true,.coordinate 7 false,.coordinate 5 false,.coordinate 13 true,.physical 27,.physical 9,.physical 23,.physical 18,.physical 13,.physical 10,.physical 24,.physical 31,.physical 6,.physical 14,.physical 11,.physical 37,.physical 36,.physical 19,.physical 12,.physical 29,.physical 34,.physical 8,.physical 28,.physical 25,.physical 51,.physical 0,.physical 47,.physical 1,.physical 2,.physical 48,.physical 49,.physical 50,.physical 45,.physical 46,.physical 43,.physical 44,.physical 42,.physical 41],
   [(1,[0,1]),
    (3,[2,3]),
    (2,[1,4]),
    (5,[5,6,7]),
    (2,[2,4,5]),
    (13,[4,5,8]),
    (8,[3,3,5]),
    (1,[9,9,10]),
    (57,[6,7,9]),
    (30,[6,9,11]),
    (59,[4,8,9]),
    (95,[4,9,12]),
    (1,[1,6,13]),
    (2,[4,8,13]),
    (22,[8,13,14]),
    (3,[1,8,13]),
    (17,[4,12,13]),
    (2,[1,13,14]),
    (15,[3,13,15]),
    (1,[3,13,16]),
    (1,[1,3,13]),
    (8,[4,4,17]),
    (1,[6,7,18]),
    (1,[4,8,18]),
    (8,[4,4,18]),
    (1,[4,12,18]),
    (30,[6,7,19]),
    (1,[2,14,19]),
    (1,[2,19,20]),
    (4,[2,12,19]),
    (1,[2,11,19]),
    (12,[4,8,19]),
    (34,[4,12,19]),
    (4,[0,6,7]),
    (6,[0,6,11]),
    (6,[0,1,21]),
    (2,[0,2,14]),
    (4,[0,4,8]),
    (1,[0,1,8]),
    (1,[0,7,14]),
    (2,[0,1,20]),
    (4,[0,1,12]),
    (1,[0,1,3]),
    (34,[6,6,11]),
    (98,[6,7,21]),
    (3,[2,6,11]),
    (2,[2,3,6]),
    (21,[1,4,6]),
    (27,[6,7,12]),
    (1,[6,7,22]),
    (1,[6,7,23]),
    (67,[6,11,23]),
    (1,[6,7,24]),
    (27,[8,12,21]),
    (87,[4,12,21]),
    (18,[12,14,21]),
    (23,[7,14,21]),
    (1,[3,16,21]),
    (2,[1,21,23]),
    (4,[1,7,21]),
    (11,[7,10,25]),
    (3,[10,11,25]),
    (22,[7,23,25]),
    (20,[2,4,8]),
    (3,[2,8,14]),
    (3,[2,8,26]),
    (2,[2,8,12]),
    (16,[2,8,10]),
    (19,[2,8,23]),
    (2,[2,14,20]),
    (2,[2,10,14]),
    (2,[2,7,14]),
    (2,[2,3,3]),
    (11,[8,8,26]),
    (1,[8,8,10]),
    (4,[8,8,22]),
    (7,[4,8,10]),
    (37,[8,10,14]),
    (1,[8,12,20]),
    (1,[3,8,27]),
    (11,[7,8,16]),
    (29,[8,12,26]),
    (21,[3,7,8]),
    (27,[1,4,28]),
    (1,[4,24,28]),
    (1,[24,26,28]),
    (3,[12,24,28]),
    (2,[22,24,28]),
    (8,[4,4,4]),
    (16,[4,7,14]),
    (8,[3,4,15]),
    (4,[4,10,16]),
    (1,[4,7,16]),
    (1,[4,24,26]),
    (33,[4,12,12]),
    (3,[4,12,24]),
    (33,[1,4,10]),
    (25,[1,4,23]),
    (3,[4,22,24]),
    (5,[4,7,23]),
    (1,[7,14,14]),
    (1,[7,14,16]),
    (1,[7,12,14]),
    (12,[10,10,14]),
    (69,[3,12,27]),
    (8,[3,3,27]),
    (24,[1,10,12]),
    (12,[10,11,23]),
    (2,[1,3,7]),
    (7,[6,29]),
    (1,[26,29]),
    (21,[8,30]),
    (2,[1,30]),
    (1,[3,30]),
    (1,[26,31]),
    (4,[12,31]),
    (3,[22,31]),
    (20,[32]),
    (8,[5,32]),
    (4,[28,32]),
    (69,[12,32]),
    (8,[3,32]),
    (8,[33]),
    (53,[28,33]),
    (2,[12,33]),
    (47,[10,33]),
    (1,[23,33]),
    (1,[3,33]),
    (6,[34]),
    (1,[9,34]),
    (21,[6,34]),
    (1,[4,34]),
    (2,[22,34]),
    (46,[35]),
    (13,[5,35]),
    (59,[9,35]),
    (2,[13,35]),
    (1,[18,35]),
    (14,[19,35]),
    (87,[21,35]),
    (25,[25,35]),
    (26,[28,35]),
    (33,[12,35]),
    (14,[22,35]),
    (34,[23,35]),
    (25,[7,36]),
    (1,[14,37]),
    (4,[1,37]),
    (3,[2,38]),
    (37,[10,38]),
    (45,[2,39]),
    (2,[1,39]),
    (18,[40]),
    (5,[5,40]),
    (12,[21,40]),
    (2,[25,40]),
    (11,[8,40]),
    (18,[12,40]),
    (47,[22,40]),
    (1,[3,40]),
    (33,[5,41]),
    (3,[9,41]),
    (53,[0,41]),
    (24,[6,41]),
    (22,[8,41]),
    (2,[16,41]),
    (3,[11,41]),
    (26,[42]),
    (69,[17,42]),
    (69,[18,42]),
    (21,[19,42]),
    (1,[0,42]),
    (34,[6,42]),
    (1,[25,42]),
    (7,[28,42]),
    (13,[4,42]),
    (69,[23,42]),
    (14,[43]),
    (18,[6,43]),
    (53,[28,43]),
    (1,[4,43]),
    (12,[10,43]),
    (49,[44]),
    (15,[9,44]),
    (69,[6,44]),
    (70,[21,44]),
    (9,[28,44]),
    (15,[4,44]),
    (1,[23,44]),
    (100,[45]),
    (70,[13,45]),
    (10,[28,45]),
    (51,[4,46]),
    (7,[14,47]),
    (3,[26,47]),
    (1,[8,48]),
    (10,[7,49]),
    (4,[7,50]),
    (1,[7,51]),
    (14,[7,52]),
    (49,[7,53]),
    (1,[7,54]),
    (1,[8,55]),
    (2,[26,56]),
    (1,[3,56]),
    (7,[7,57]),
    (2,[7,58]),
    (9,[7,59]),
    (1,[1,60]),
    (10,[7,61]),
    (9,[7,62])]⟩

theorem terminalRootppppmmpppmp_checked : combinationRootppppmmpppmp.check polynomialsRootppppmmpppmp boxRootppppmmpppmp = true := by decide +kernel

theorem caseRootppppmmpppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmpppmp) : False :=
  Combination.false_of_check (boxRootppppmmpppmp_sound S hp) (factorsRootppppmmpppmp_sound S hp) terminalRootppppmmpppmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
