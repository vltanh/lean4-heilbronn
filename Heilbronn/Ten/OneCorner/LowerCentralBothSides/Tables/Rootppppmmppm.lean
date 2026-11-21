module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmpp

/-! Exact signed and affine deductions for rootppppmmppm. -/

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

def pathRootppppmmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) false]

def inputRootppppmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(352921/500000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppm) : inputRootppppmmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppm) (by decide +kernel) hp))) (boxRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmppm : List SignStep := [
   .box (0,5,9) true (86037429573/1000000000000),
   .box (0,6,9) true (-7811147113/50000000000),
   .box (0,7,9) true (-8274888071/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (-6335729811/1000000000000),
   .box (3,6,9) false (16677520531/200000000000),
   .box (4,5,8) true (71329139399/1000000000000),
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,0,6) true),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,3,4⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .capacity ⟨(0,2,3),[5,6],7,Bracket.fact (3,0,7) false⟩ true (773694375201/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false)]

def tableRootppppmmppm : List SFact := conclusions (initial ++ pathRootppppmmppm) traceRootppppmmppm

theorem signsRootppppmmppm_checked :
    replaySigns inputRootppppmmppm (initial ++ pathRootppppmmppm) traceRootppppmmppm = some tableRootppppmmppm := by decide +kernel

theorem signsRootppppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppm) : AllHold (SFact.Holds V) tableRootppppmmppm :=
  S.stage_signs hp (inputRootppppmmppm_sound S hp) signsRootppppmmppm_checked

def seedsRootppppmmppm : List (Seed × ℚ) := [
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(143897/1000000)⟩ 0,(143897/1000000)),
   (.ancestor ⟨127,true,(4109/20000)⟩ 1,(4109/20000)),
   (.ancestor ⟨129,true,(57447/500000)⟩ 2,(57447/500000)),
   (.ancestor ⟨136,true,(14343/50000)⟩ 3,(14343/50000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(106961/1000000)⟩ 5,(106961/1000000)),
   (.ancestor ⟨178,true,(125031/1000000)⟩ 6,(125031/1000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,7) true [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨279,true,(69449/500000)⟩ 7,(69449/500000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨369,true,(297483/1000000)⟩ 8,(297483/1000000)),
   (.ancestor ⟨378,true,(128753/1000000)⟩ 9,(128753/1000000)),
   (.ancestor ⟨379,true,(111483/1000000)⟩ 10,(111483/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.ancestor ⟨469,true,(38869/125000)⟩ 11,(38869/125000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨136,false,(9912/15625)⟩ 12,(9912/15625)),
   (.ancestor ⟨237,false,(58131/100000)⟩ 13,(58131/100000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨369,false,(126087/200000)⟩ 14,(126087/200000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000))]

def ancestorsRootppppmmppm : Array Endpoint := #[
   ⟨126,true,(143897/1000000)⟩,
   ⟨127,true,(4109/20000)⟩,
   ⟨129,true,(57447/500000)⟩,
   ⟨136,true,(14343/50000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨157,true,(106961/1000000)⟩,
   ⟨178,true,(125031/1000000)⟩,
   ⟨279,true,(69449/500000)⟩,
   ⟨369,true,(297483/1000000)⟩,
   ⟨378,true,(128753/1000000)⟩,
   ⟨379,true,(111483/1000000)⟩,
   ⟨469,true,(38869/125000)⟩,
   ⟨136,false,(9912/15625)⟩,
   ⟨237,false,(58131/100000)⟩,
   ⟨369,false,(126087/200000)⟩]

theorem seedsRootppppmmppm_checked :
    (seedsRootppppmmppm.all (fun (b,v) => b.check inputRootppppmmppm tableRootppppmmppm ancestorsRootppppmmppm v)) = true := by decide +kernel

private theorem ancestorRootppppmmppmValue0 :
    recordAt recordsRootppppmmpp 158 = (⟨126,true,(143897/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue1 :
    recordAt recordsRootppppmmpp 150 = (⟨127,true,(4109/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue2 :
    recordAt recordsRootppppmmpp 66 = (⟨129,true,(57447/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue3 :
    recordAt recordsRootppppmmpp 74 = (⟨136,true,(14343/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue5 :
    recordAt recordsRootppppmmpp 94 = (⟨157,true,(106961/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue6 :
    recordAt recordsRootppppmmpp 69 = (⟨178,true,(125031/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue7 :
    recordAt recordsRootppppmmpp 160 = (⟨279,true,(69449/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue8 :
    recordAt recordsRootppppmmpp 77 = (⟨369,true,(297483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue9 :
    recordAt recordsRootppppmmpp 175 = (⟨378,true,(128753/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue10 :
    recordAt recordsRootppppmmpp 64 = (⟨379,true,(111483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue11 :
    recordAt recordsRootppppmmpp 179 = (⟨469,true,(38869/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue12 :
    recordAt recordsRootppppmmpp 165 = (⟨136,false,(9912/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue13 :
    recordAt recordsRootppppmmpp 153 = (⟨237,false,(58131/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmValue14 :
    recordAt recordsRootppppmmpp 166 = (⟨369,false,(126087/200000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppm) : RecordsHold A ancestorsRootppppmmppm := by
  intro i hi
  have h : i < 15 := hi
  interval_cases i
  · change (⟨126,true,(143897/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue0 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 158)
  · change (⟨127,true,(4109/20000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue1 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 150)
  · change (⟨129,true,(57447/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue2 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 66)
  · change (⟨136,true,(14343/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue3 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 74)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppm) (by decide +kernel) hp)) 137)
  · change (⟨157,true,(106961/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue5 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 94)
  · change (⟨178,true,(125031/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue6 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 69)
  · change (⟨279,true,(69449/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue7 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 160)
  · change (⟨369,true,(297483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue8 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 77)
  · change (⟨378,true,(128753/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue9 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 175)
  · change (⟨379,true,(111483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue10 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 64)
  · change (⟨469,true,(38869/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue11 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 179)
  · change (⟨136,false,(9912/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue12 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 165)
  · change (⟨237,false,(58131/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue13 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 153)
  · change (⟨369,false,(126087/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmValue14 ▸ (S.area_record (recordsRootppppmmpp_sound S (scope_sound (earlier := pathRootppppmmpp) (later := pathRootppppmmppm) (by decide +kernel) hp)) 166)

def stepsRootppppmmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [38,2,4],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [38,17,4],⟨25,false,(80339/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,15],⟨135,true,(292961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,5,6⟩)) [18,4,27,1,49],⟨36,true,(124539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,8))) [20,1,40],⟨38,true,(367/1000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [1],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [38,17,4,2,0,9,12],⟨159,true,(98901/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,10,7,54,1],⟨26,true,(46719/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [44,29,24,18,6,51,15],⟨156,true,(127223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [47,35,32,29,51,57,55],⟨157,true,(16567/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,58],⟨135,true,(39817/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [5,0,12,54,37],⟨129,true,(21023/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [20,54,5,3,38],⟨128,true,(166841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,8,56,39],⟨126,true,(14877/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [5,35,12,24,60,29,45],⟨167,true,(53323/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [5,38,54],⟨13,true,(122861/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [29,11,63],⟨136,true,(146323/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,1,true⟩) [38,17,4,2,54,64],⟨15,true,(157261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [38,17,4,2,0,60,12],⟨159,true,(105307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,62,54,1],⟨26,true,(596/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [42,18,65,62,42],⟨126,false,(247057/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [49,27,23,18,60,12,67],⟨169,true,(58807/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [44,29,24,18,6,59,58],⟨156,true,(135407/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [47,35,32,29,59,71,67],⟨157,true,(35521/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,1,2,false⟩) [48,36,32,31,5,61,60],⟨127,true,(29317/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,73,11],⟨237,false,(17257/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,72],⟨135,true,(82021/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,73,68,39],⟨126,true,(157929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,25,74],⟨269,true,(35067/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,77,11,43],⟨279,true,(139927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,76],⟨136,false,(628831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,76,54,1],⟨26,true,(39589/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [79,29,63,11,14,26,34],⟨479,true,(125233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [74,29,24,18,6,75,72],⟨156,true,(17607/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [74,29,24,18,21,78],⟨269,true,(140441/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [45,30,83,18,42,12],⟨136,false,(313491/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,83,18,45],⟨369,false,(623243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [85,35,32,29,5,76,60],⟨127,true,(239451/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [85,35,32,29,75,82,67],⟨157,true,(36227/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,86,11],⟨237,false,(547309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,87],⟨135,true,(82727/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [81,33,35],⟨469,true,(311233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,86,80,39],⟨126,true,(20223/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,78,88],⟨269,true,(70851/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,92,11,84],⟨279,true,(35447/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,91],⟨136,false,(39061/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,91,54,1],⟨26,true,(100493/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [94,29,63,11,14,26,90],⟨479,true,(62737/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [88,29,24,18,6,89,87],⟨156,true,(71123/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [88,29,24,18,21,93],⟨269,true,(142019/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,98,18,45],⟨369,false,(124333/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [99,35,32,29,5,91,60],⟨127,true,(6059/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [99,35,32,29,89,97,67],⟨157,true,(1821/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,100,11],⟨237,false,(1361/2500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,101],⟨135,true,(2073/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [96,33,35],⟨469,true,(155737/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,100,95,39],⟨126,true,(81841/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,93,102],⟨269,true,(142777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,106,11,94],⟨279,true,(142403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,105],⟨136,false,(311539/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,105,54,1],⟨26,true,(50621/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [108,29,63,11,14,26,104],⟨479,true,(125609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [102,29,24,18,6,103,101],⟨156,true,(142773/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [102,29,24,18,21,107],⟨269,true,(71441/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,112,18,45],⟨369,false,(310401/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [113,35,32,29,5,105,60],⟨127,true,(243801/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [113,35,32,29,103,111,67],⟨157,true,(145947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,114,11],⟨237,false,(542959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,115],⟨135,true,(331947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [110,33,35],⟨469,true,(311609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,114,109,39],⟨126,true,(41157/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,107,116],⟨269,true,(71631/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,120,11,108],⟨279,true,(14291/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,119],⟨136,false,(155533/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,119,54,1],⟨26,true,(20323/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [122,29,63,11,14,26,118],⟨479,true,(62839/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [116,29,24,18,6,117,115],⟨156,true,(35749/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [116,29,24,18,21,121],⟨269,true,(143349/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,126,18,45],⟨369,false,(124067/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [127,35,32,29,5,119,60],⟨127,true,(61131/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [127,35,32,29,117,125,67],⟨157,true,(146057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,128,11],⟨237,false,(135559/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,129],⟨135,true,(332057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [124,33,35],⟨469,true,(155839/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,128,123,39],⟨126,true,(165103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,121,130],⟨269,true,(7177/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,134,11,122],⟨279,true,(2237/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,133],⟨136,false,(621657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,133,54,1],⟨26,true,(40721/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [136,29,63,11,14,26,132],⟨479,true,(62857/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [130,29,24,18,6,131,129],⟨156,true,(143101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [130,29,24,18,21,135],⟨269,true,(4487/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,140,18,45],⟨369,false,(6201/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [141,35,32,29,5,133,60],⟨127,true,(122443/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [141,35,32,29,131,139,67],⟨157,true,(36527/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,142,11],⟨237,false,(270937/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,143],⟨135,true,(83027/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [138,33,35],⟨469,true,(155857/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,142,137,39],⟨126,true,(82671/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,135,144],⟨269,true,(449/3125)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,148,11,136],⟨279,true,(143299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,147],⟨136,false,(310709/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,147,54,1],⟨26,true,(203793/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [150,29,63,11,14,26,146],⟨479,true,(31433/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [144,29,24,18,6,145,143],⟨156,true,(8947/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [144,29,24,18,21,149],⟨269,true,(71851/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,154,18,45],⟨369,false,(309991/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [155,35,32,29,5,147,60],⟨127,true,(245069/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [155,35,32,29,145,153,67],⟨157,true,(146133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,156,11],⟨237,false,(541691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,157],⟨135,true,(332133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [152,33,35],⟨469,true,(77933/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,156,151,39],⟨126,true,(165463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,149,158],⟨269,true,(143751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,162,11,150],⟨279,true,(28673/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,161],⟨136,false,(621297/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,161,54,1],⟨26,true,(203889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [164,29,63,11,14,26,160],⟨479,true,(125741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [158,29,24,18,6,159,157],⟨156,true,(143177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [158,29,24,18,21,163],⟨269,true,(71881/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,168,18,45],⟨369,false,(309961/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [169,35,32,29,5,161,60],⟨127,true,(245161/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [169,35,32,29,159,167,67],⟨157,true,(29229/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,170,11],⟨237,false,(541599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,171],⟨135,true,(66429/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [166,33,35],⟨469,true,(311741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,170,165,39],⟨126,true,(41381/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,163,172],⟨269,true,(143787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,176,11,164],⟨279,true,(71699/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,175],⟨136,false,(155309/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,175,54,1],⟨26,true,(203937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [178,29,63,11,14,26,174],⟨479,true,(25149/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [172,29,24,18,6,173,171],⟨156,true,(14319/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [172,29,24,18,21,177],⟨269,true,(8987/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,182,18,45],⟨369,false,(154973/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [183,35,32,29,5,175,60],⟨127,true,(30651/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [183,35,32,29,173,181,67],⟨157,true,(146151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,184,11],⟨237,false,(33847/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,185],⟨135,true,(332151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [180,33,35],⟨469,true,(62349/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,184,179,39],⟨126,true,(33111/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,177,186],⟨269,true,(28761/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,190,11,178],⟨279,true,(28683/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,189],⟨136,false,(124241/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,189,54,1],⟨26,true,(203961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [192,29,63,11,14,26,188],⟨479,true,(31437/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [186,29,24,18,6,187,185],⟨156,true,(35799/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [186,29,24,18,21,191],⟨269,true,(2247/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,196,18,45],⟨369,false,(154969/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [197,35,32,29,5,189,60],⟨127,true,(15327/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [197,35,32,29,187,195,67],⟨157,true,(73077/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,198,11],⟨237,false,(67691/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,199],⟨135,true,(166077/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [194,33,35],⟨469,true,(77937/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,198,193,39],⟨126,true,(16557/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,191,200],⟨269,true,(71907/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,204,11,192],⟨279,true,(143423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,203],⟨136,false,(62119/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,203,54,1],⟨26,true,(203973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [206,29,63,11,14,26,202],⟨479,true,(125749/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [200,29,24,18,6,201,199],⟨156,true,(143199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [200,29,24,18,21,205],⟨269,true,(28763/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,210,18,45],⟨369,false,(619869/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [211,35,32,29,5,203,60],⟨127,true,(245243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [211,35,32,29,201,209,67],⟨157,true,(36539/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,212,11],⟨237,false,(541517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [28,11,213],⟨135,true,(83039/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [208,33,35],⟨469,true,(311749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,212,207,39],⟨126,true,(82789/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,205,214],⟨269,true,(71909/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,218,11,206],⟨279,true,(143427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,217],⟨136,false,(310591/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,217,54,1],⟨26,true,(203979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [214,29,24,18,6,215,213],⟨156,true,(143201/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [214,29,24,18,21,219],⟨269,true,(143819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [45,30,223,18,45],⟨369,false,(123973/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [224,35,32,29,5,217,60],⟨127,true,(245249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [224,35,32,29,215,222,67],⟨157,true,(146157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,225,11],⟨237,false,(541511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,225,221,39],⟨126,true,(82791/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,219,227],⟨269,true,(143821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,229,11,220],⟨279,true,(14343/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,228],⟨136,false,(310589/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [45,18,229],⟨369,false,(619863/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,228,54,1],⟨26,true,(101991/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [231,29,63,11,14,26,216],⟨479,true,(503/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [232,35,32,29,5,228,60],⟨127,true,(61313/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,235,11],⟨237,false,(135377/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,235,233,39],⟨126,true,(10349/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,230,236],⟨269,true,(71911/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,12,35,5,238,11,231],⟨279,true,(143431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [45,18,238],⟨369,false,(309931/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,237,54,1],⟨26,true,(12749/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [45,32,239,19,54,64,0],⟨17,true,(25849/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [240,35,32,29,5,237,60],⟨127,true,(122627/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [42,243,11],⟨237,false,(270753/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [22,243,13],⟨124,true,(215627/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [19,54,243,1,42],⟨27,true,(206779/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [24,54,243,241,39],⟨126,true,(33117/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [21,24,18,239,244],⟨269,true,(143823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [18,42,247],⟨136,false,(24847/40000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [245],⟨234,false,(284373/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [42,18,65,247,54,1],⟨26,true,(40797/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [244,29,24,18,54,64,242],⟨16,true,(197197/500000)⟩⟩]

def recordsRootppppmmppm : Array Endpoint := recordsThrough seedsRootppppmmppm stepsRootppppmmppm 204

private theorem areaRootppppmmppmSlice0 :
    runArea tableRootppppmmppm (seedRecords seedsRootppppmmppm) ((stepsRootppppmmppm.drop 0).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 20) := by decide +kernel

private theorem areaRootppppmmppmSlice1 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 20) ((stepsRootppppmmppm.drop 20).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 40) := by decide +kernel

private theorem areaRootppppmmppmSlice2 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 40) ((stepsRootppppmmppm.drop 40).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 60) := by decide +kernel

private theorem areaRootppppmmppmSlice3 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 60) ((stepsRootppppmmppm.drop 60).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 80) := by decide +kernel

private theorem areaRootppppmmppmSlice4 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 80) ((stepsRootppppmmppm.drop 80).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 100) := by decide +kernel

private theorem areaRootppppmmppmSlice5 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 100) ((stepsRootppppmmppm.drop 100).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 120) := by decide +kernel

private theorem areaRootppppmmppmSlice6 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 120) ((stepsRootppppmmppm.drop 120).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 140) := by decide +kernel

private theorem areaRootppppmmppmSlice7 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 140) ((stepsRootppppmmppm.drop 140).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 160) := by decide +kernel

private theorem areaRootppppmmppmSlice8 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 160) ((stepsRootppppmmppm.drop 160).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 180) := by decide +kernel

private theorem areaRootppppmmppmSlice9 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 180) ((stepsRootppppmmppm.drop 180).take 20) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 200) := by decide +kernel

private theorem areaRootppppmmppmSlice10 :
    runArea tableRootppppmmppm (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 200) ((stepsRootppppmmppm.drop 200).take 4) =
      some (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 204) := by decide +kernel

theorem recordsRootppppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppm) : RecordsHold A recordsRootppppmmppm := by
  have hsigns := signsRootppppmmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmppm_sound S hp) (ancestorsRootppppmmppm_sound S hp) seedsRootppppmmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 20) :=
    S.run_area hsigns hbase areaRootppppmmppmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 40) :=
    S.run_area hsigns h0 areaRootppppmmppmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 60) :=
    S.run_area hsigns h1 areaRootppppmmppmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 80) :=
    S.run_area hsigns h2 areaRootppppmmppmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 100) :=
    S.run_area hsigns h3 areaRootppppmmppmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 120) :=
    S.run_area hsigns h4 areaRootppppmmppmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 140) :=
    S.run_area hsigns h5 areaRootppppmmppmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 160) :=
    S.run_area hsigns h6 areaRootppppmmppmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 180) :=
    S.run_area hsigns h7 areaRootppppmmppmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 200) :=
    S.run_area hsigns h8 areaRootppppmmppmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppppmmppm stepsRootppppmmppm 204) :=
    S.run_area hsigns h9 areaRootppppmmppmSlice10
  exact h10

def factorsRootppppmmppm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,3),5,0,3,true⟩,38,17,4,2,0,1,0⟩,[((-93/1000),[1,2]),((773694375201/1000000000000),[2,4]),((-773694375201/1000000000000),[5])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,42,18,65,247,54,0,1⟩,[((-93/1000),[0,1]),((-33117/200000),[1,2]),((219939895383/250000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,1,true⟩,42,19,11,243,0,54,64⟩,[((-122627/500000),[0]),((-93/1000),[0,1]),((219939895383/250000000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,2,false⟩,42,19,11,243,54,0,1⟩,[((-279/1000),[0,1]),((-122627/500000),[1,2]),((219939895383/250000000000),[1,9])]⟩,
   ⟨.endpoint (0,2,5) true 50,[((80339/200000),[]),((-1),[1,5])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,7) true 19,[((-279/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 20,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 21,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 18,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 239,[((-143431/1000000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 248,[((-143823/1000000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (1,3,9) true 12,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) false 65,[((-146323/500000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 14,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,3) true 1,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 246,[((-206779/500000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,6) true 251,[((-40797/200000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 53,[((-367/1000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 4,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,2) false 54,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,5) false 66,[((-157261/1000000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 252,[((-197197/500000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (7,8,9) false 36,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (2,3,4,7) [6] false) true,[((551/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,3]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,6) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,13]),((-1),[6,13]),((-1),[7]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),41,1⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,4,7) [6] true (.standard 0),(2,3,7),(2,3,4),(2,4,7),true,true,true,(2697/5000),19,250⟩,[((60159933/500000000),[]),((651/2500),[1]),((154173/500000),[1,2]),((-284373/500000),[1,9]),((-279/1000),[2,3]),((-14673/500000),[2,8]),((2697/5000),[3,9]),((-2697/5000),[8]),((14673/500000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,3,4) [6,7] true (.standard 1),(2,4,9),(2,3,9),(3,4,9),true,true,true,(53103/62500),46,21⟩,[((15633969/50000000),[]),((-2432/15625),[1]),((77373/100000),[1,2]),((-309041/500000),[1,13]),((-53103/62500),[2,3]),((37959/500000),[2,12]),((347/500),[3,13]),((-347/500),[12]),((-37959/500000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,1) true,(1,2,6),(1,2,9),(2,6,9),true,true,true,(1023/1000),69,60⟩,[((-5193879311/62500000000),[]),((180351/500000),[0,1]),((-26713/31250),[0,6]),((247057/500000),[0,12]),((21023/125000),[1,7]),((-264443/500000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmmppm : List Polynomial := factorsRootppppmmppm.map PhysicalFactor.polynomial

theorem factorsRootppppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppm) : ∀ p ∈ polynomialsRootppppmmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmppm_sound S hp) (signsRootppppmmppm_sound S hp) (recordsRootppppmmppm_sound S hp)
  decide +kernel

def midRootppppmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((395423/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((19657/50000),(171459/200000)),((37733/200000),(5929/10000)),((156613/500000),(352921/500000)),((364047/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmppm : Box := [((409403/500000),(10997/12500)),((197213/250000),(879439/1000000)),((409403/500000),(879759/1000000)),((154743/250000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((621201/1000000),(424567/500000)),((240669/1000000),(550249/1000000)),((23389/62500),(647057/1000000)),((102199/200000),(19669/25000)),((937357/1000000),1),((105749/1000000),(43931/100000)),((10571/100000),(4383/20000)),((473167/500000),1)]

def cutsRootppppmmppm : List Cut := [
   ⟨15,1,true,(197213/250000)⟩,
   ⟨15,2,true,(789139/1000000)⟩,
   ⟨20,0,true,(789139/1000000)⟩,
   ⟨18,11,false,(512759/1000000)⟩,
   ⟨7,10,true,(919943/1000000)⟩,
   ⟨7,11,false,(43931/100000)⟩,
   ⟨8,12,false,(240007/1000000)⟩,
   ⟨12,13,true,(909341/1000000)⟩,
   ⟨14,3,true,(273379/500000)⟩,
   ⟨14,13,true,(920233/1000000)⟩,
   ⟨4,5,false,(101843/200000)⟩,
   ⟨21,4,true,(89377/500000)⟩,
   ⟨17,7,true,(231949/1000000)⟩,
   ⟨22,6,true,(448297/1000000)⟩,
   ⟨9,6,false,(854979/1000000)⟩,
   ⟨16,9,true,(117563/250000)⟩,
   ⟨6,8,false,(167531/250000)⟩,
   ⟨11,6,true,(504997/1000000)⟩,
   ⟨10,8,true,(180329/500000)⟩,
   ⟨19,4,true,(225913/1000000)⟩,
   ⟨19,5,false,(449821/1000000)⟩,
   ⟨13,7,false,(293557/500000)⟩,
   ⟨29,2,true,(409403/500000)⟩,
   ⟨29,10,true,(937357/1000000)⟩,
   ⟨24,7,false,(578931/1000000)⟩,
   ⟨30,8,false,(331567/500000)⟩,
   ⟨31,12,false,(47451/200000)⟩,
   ⟨26,4,false,(572213/1000000)⟩,
   ⟨27,8,false,(653081/1000000)⟩,
   ⟨28,7,false,(573793/1000000)⟩,
   ⟨32,6,true,(599213/1000000)⟩,
   ⟨5,0,true,(409403/500000)⟩,
   ⟨0,5,false,(41999/100000)⟩,
   ⟨1,7,true,(240669/1000000)⟩,
   ⟨2,8,true,(362163/1000000)⟩,
   ⟨3,9,true,(487931/1000000)⟩,
   ⟨12,13,true,(14672/15625)⟩,
   ⟨14,3,true,(154743/250000)⟩,
   ⟨14,13,true,(473167/500000)⟩,
   ⟨9,6,false,(852361/1000000)⟩,
   ⟨10,8,true,(93117/250000)⟩,
   ⟨23,8,true,(23389/62500)⟩,
   ⟨23,9,true,(252453/500000)⟩,
   ⟨19,5,false,(41041/100000)⟩,
   ⟨24,7,false,(568081/1000000)⟩,
   ⟨25,8,false,(648637/1000000)⟩,
   ⟨31,12,false,(4383/20000)⟩,
   ⟨26,4,false,(281377/500000)⟩,
   ⟨28,7,false,(34669/62500)⟩,
   ⟨32,6,true,(621201/1000000)⟩,
   ⟨9,6,false,(169949/200000)⟩,
   ⟨23,9,true,(254699/500000)⟩,
   ⟨19,5,false,(50261/125000)⟩,
   ⟨25,8,false,(647467/1000000)⟩,
   ⟨26,4,false,(560757/1000000)⟩,
   ⟨28,7,false,(550249/1000000)⟩,
   ⟨9,6,false,(424567/500000)⟩,
   ⟨23,9,true,(25529/50000)⟩,
   ⟨19,5,false,(100083/250000)⟩,
   ⟨25,8,false,(647159/1000000)⟩,
   ⟨26,4,false,(112067/200000)⟩,
   ⟨23,9,true,(127723/250000)⟩,
   ⟨19,5,false,(9999/25000)⟩,
   ⟨25,8,false,(323539/500000)⟩,
   ⟨26,4,false,(280123/500000)⟩,
   ⟨23,9,true,(255487/500000)⟩,
   ⟨19,5,false,(199941/500000)⟩,
   ⟨25,8,false,(647057/1000000)⟩,
   ⟨26,4,false,(560227/1000000)⟩,
   ⟨23,9,true,(102199/200000)⟩,
   ⟨19,5,false,(79973/200000)⟩]

theorem midRootppppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppm) : midRootppppmmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppm) : boxRootppppmmppm.Holds x := by
  have hb := midRootppppmmppm_sound S hp
  have hf := factorsRootppppmmppm_sound S hp
  have b0 : Box.Holds [((409403/500000),(10997/12500)),((197213/250000),(879439/1000000)),((409403/500000),(879759/1000000)),((273379/500000),(10993/12500)),((225913/1000000),(572213/1000000)),((105749/1000000),(449821/1000000)),((599213/1000000),(854979/1000000)),((231949/1000000),(573793/1000000)),((180329/500000),(653081/1000000)),((117563/250000),(19669/25000)),((937357/1000000),1),((105749/1000000),(43931/100000)),((10571/100000),(47451/200000)),((920233/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((409403/500000),(10997/12500)),((197213/250000),(879439/1000000)),((409403/500000),(879759/1000000)),((154743/250000),(10993/12500)),((225913/1000000),(112067/200000)),((105749/1000000),(9999/25000)),((621201/1000000),(424567/500000)),((240669/1000000),(550249/1000000)),((23389/62500),(323539/500000)),((127723/250000),(19669/25000)),((937357/1000000),1),((105749/1000000),(43931/100000)),((10571/100000),(4383/20000)),((473167/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmmppm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((409403/500000),(10997/12500)),((197213/250000),(879439/1000000)),((409403/500000),(879759/1000000)),((154743/250000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((621201/1000000),(424567/500000)),((240669/1000000),(550249/1000000)),((23389/62500),(647057/1000000)),((102199/200000),(19669/25000)),((937357/1000000),1),((105749/1000000),(43931/100000)),((10571/100000),(4383/20000)),((473167/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmmppm.drop 64).take 7) (by decide +kernel)
  exact b2

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
