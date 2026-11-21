module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmmpp

/-! Exact signed and affine deductions for rootppppmppmmppm. -/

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

def pathRootppppmppmmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) true,Bracket.fact (3,7,9) false]

def inputRootppppmppmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((385893/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((91067/250000),(171459/200000)),((37733/200000),(635977/1000000)),((129987/500000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppm) : inputRootppppmppmmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppm) (by decide +kernel) hp))) (boxRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmmppm : List SignStep := [
   .box (0,6,9) true (-7372970129/500000000000),
   .box (0,7,8) false (5444209739/62500000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (76039322839/1000000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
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
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (16783673787/25000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmmppm : List SFact := conclusions (initial ++ pathRootppppmppmmppm) traceRootppppmppmmppm

theorem signsRootppppmppmmppm_checked :
    replaySigns inputRootppppmppmmppm (initial ++ pathRootppppmppmmppm) traceRootppppmppmmppm = some tableRootppppmppmmppm := by decide +kernel

theorem signsRootppppmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppm) : AllHold (SFact.Holds V) tableRootppppmppmmppm :=
  S.stage_signs hp (inputRootppppmppmmppm_sound S hp) signsRootppppmppmmppm_checked

def seedsRootppppmppmmppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(203829840279/1000000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(296597/1000000)⟩ 0,(296597/1000000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 1,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 2,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 3,(374863/1000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 4,(156869/1000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨128,true,(70599/250000)⟩ 5,(70599/250000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(42371/250000)⟩ 6,(42371/250000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,3,9) true [7],(279/1000)),
   (.ancestor ⟨145,true,(15749/50000)⟩ 7,(15749/50000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨157,true,(6449/50000)⟩ 8,(6449/50000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(306157/1000000)⟩ 9,(306157/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.ancestor ⟨248,true,(16037/125000)⟩ 10,(16037/125000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨278,true,(2803/10000)⟩ 11,(2803/10000)),
   (.ancestor ⟨279,true,(10441/100000)⟩ 12,(10441/100000)),
   (.ancestor ⟨346,true,(118847/1000000)⟩ 13,(118847/1000000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 14,(12089/15625)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 15,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (1,4,9) true .box,(36504349281/100000000000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 16,(674361/1000000)),
   (.ancestor ⟨237,false,(148591/250000)⟩ 17,(148591/250000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,7,8) false .box,(74861538591/125000000000)),
   (.cap (3,4,8) true .box,(63736991243/125000000000)),
   (.cap (3,5,9) false .box,(19398849251/25000000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,5,9) false .box,(16783673787/25000000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmppmmppm : Array Endpoint := #[
   ⟨16,true,(296597/1000000)⟩,
   ⟨18,true,(404027/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨128,true,(70599/250000)⟩,
   ⟨135,true,(42371/250000)⟩,
   ⟨145,true,(15749/50000)⟩,
   ⟨157,true,(6449/50000)⟩,
   ⟨237,true,(306157/1000000)⟩,
   ⟨248,true,(16037/125000)⟩,
   ⟨278,true,(2803/10000)⟩,
   ⟨279,true,(10441/100000)⟩,
   ⟨346,true,(118847/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨235,false,(674361/1000000)⟩,
   ⟨237,false,(148591/250000)⟩]

theorem seedsRootppppmppmmppm_checked :
    (seedsRootppppmppmmppm.all (fun (b,v) => b.check inputRootppppmppmmppm tableRootppppmppmmppm ancestorsRootppppmppmmppm v)) = true := by decide +kernel

private theorem ancestorRootppppmppmmppmValue0 :
    recordAt recordsRootppppmppmmpp 166 = (⟨16,true,(296597/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue1 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue2 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue3 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue4 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue5 :
    recordAt recordsRootppppmppmmpp 104 = (⟨128,true,(70599/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue6 :
    recordAt recordsRootppppmppmmpp 161 = (⟨135,true,(42371/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue7 :
    recordAt recordsRootppppmppmmpp 157 = (⟨145,true,(15749/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue8 :
    recordAt recordsRootppppmppmmpp 155 = (⟨157,true,(6449/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue9 :
    recordAt recordsRootppppmppmmpp 167 = (⟨237,true,(306157/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue10 :
    recordAt recordsRootppppmppmmpp 141 = (⟨248,true,(16037/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue11 :
    recordAt recordsRootppppmppmmpp 100 = (⟨278,true,(2803/10000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue12 :
    recordAt recordsRootppppmppmmpp 102 = (⟨279,true,(10441/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue13 :
    recordAt recordsRootppppmppmmpp 82 = (⟨346,true,(118847/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue14 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue15 :
    recordAt recordsRootppppmppmmpp 62 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue16 :
    recordAt recordsRootppppmppmmpp 69 = (⟨235,false,(674361/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmppmValue17 :
    recordAt recordsRootppppmppmmpp 86 = (⟨237,false,(148591/250000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppm) : RecordsHold A ancestorsRootppppmppmmppm := by
  intro i hi
  have h : i < 18 := hi
  interval_cases i
  · change (⟨16,true,(296597/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue0 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 166)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 135)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 144)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 141)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 124)
  · change (⟨128,true,(70599/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue5 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 104)
  · change (⟨135,true,(42371/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue6 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 161)
  · change (⟨145,true,(15749/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue7 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 157)
  · change (⟨157,true,(6449/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue8 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 155)
  · change (⟨237,true,(306157/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue9 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 167)
  · change (⟨248,true,(16037/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue10 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 141)
  · change (⟨278,true,(2803/10000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue11 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 100)
  · change (⟨279,true,(10441/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue12 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 102)
  · change (⟨346,true,(118847/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue13 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 82)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 120)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue15 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 62)
  · change (⟨235,false,(674361/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue16 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 69)
  · change (⟨237,false,(148591/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmppmValue17 ▸ (S.area_record (recordsRootppppmppmmpp_sound S (scope_sound (earlier := pathRootppppmppmmpp) (later := pathRootppppmppmmppm) (by decide +kernel) hp)) 86)

def stepsRootppppmppmmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [70,33,47],⟨279,false,(457527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [17,6,23,0,52],⟨129,true,(64897/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [35,18,31,80,62],⟨259,true,(69871/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,8,9⟩)) [34,80,35,19,62],⟨289,true,(144281/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [35,38,32,41,69],⟨269,true,(124927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [35,1,23,7,60],⟨123,true,(2137/5000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [35,1,23,7,62],⟨39,true,(569477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [33,50,40,47,79],⟨378,true,(119207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [35,6,23,12,60],⟨129,true,(176051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [35,50,82,47,75],⟨279,true,(125733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 5 9)) [31,29,81,22,35,26,74],⟨127,true,(20693/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 9)) [1,83,23,10,6,32,60],⟨126,true,(1047/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [31,49,81,43,35,48,74],⟨247,true,(33341/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [35,28,23,39,87,46,62],⟨689,true,(148213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,47,7,29,1,88,62],⟨79,true,(2969/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,9))) [35,62,65],⟨129,false,(284971/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [91,89,25],⟨124,true,(97977/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [39,90,28],⟨128,true,(2907/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,7,8,9))) [86,47,50],⟨389,true,(305207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [84],⟨134,false,(2863/5000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [95],⟨234,false,(152023/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [51,18,9,3,93,29,88],⟨579,true,(103599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,2,9,true⟩) [52,21,13,3,59,94,35],⟨259,false,(680393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [64,39,28,90,22,33,86],⟨367,true,(122369/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,39,28,90,23,35,97],⟨369,true,(332799/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,7,9,false⟩) [64,39,28,90,29,88,50],⟨679,true,(96961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [98,43,25,22,62,99],⟨237,false,(14639/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,3,4,true⟩) [98,43,25,22,98],⟨347,false,(1933/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,9),7,6,8,false⟩) [65,47,29,22,28,46,92],⟨678,true,(102457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [68,45,37,32,91,43,48],⟨467,true,(49283/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [105,102,38,32,18,21,26],⟨156,true,(110861/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [105,102,38,32,35,88],⟨269,true,(130191/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [70,103,110,32,70],⟨369,false,(633493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [71,49,88,91,34,44,97],⟨378,true,(129577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [111,104,47,102,1,4,6],⟨17,true,(379/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,0,3,true⟩) [75,50,47,112,14,60],⟨37,false,(694737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,1,2,false⟩) [75,50,47,112,84,96,87],⟨127,true,(44577/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,2,4,true⟩) [75,50,47,112,30,36,71],⟨247,false,(108773/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [76,100,49,48,42,45,103],⟨367,true,(130207/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [77,104,49,108,24,109,27],⟨157,true,(32483/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [109,3,15],⟨16,true,(296861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [48,25,118],⟨145,true,(78983/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,117],⟨237,true,(316207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [38,39,107],⟨278,true,(288457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [39,110,92],⟨289,true,(92851/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [112,47,50],⟨389,true,(315577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [84,120,18,20,63],⟨135,true,(45761/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [35,18,31,87,62],⟨259,true,(78821/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [35,50,123,47,75],⟨279,true,(68167/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,22,10,113,32,114],⟨126,true,(108523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [31,49,126,43,35,48,74],⟨247,true,(13551/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 8 9)) [34,49,124,129,123,43,70],⟨478,true,(25083/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,47,7,29,1,127,62],⟨79,true,(19527/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [129,115,25],⟨124,true,(90279/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [39,128,28],⟨128,true,(294523/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [122,116],⟨248,true,(67551/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [132],⟨234,false,(109721/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [51,18,9,3,131,29,127],⟨579,true,(105807/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,39,28,128,23,35,124],⟨369,true,(167197/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,7,9,false⟩) [64,39,28,128,29,127,50],⟨679,true,(24561/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [98,43,25,22,62,135],⟨237,false,(287949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [68,45,37,32,129,43,48],⟨467,true,(49431/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [139,117,38,32,18,125,118],⟨156,true,(3547/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [139,117,38,32,35,127],⟨269,true,(16761/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [70,137,142,32,70],⟨369,false,(157399/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,3,true⟩) [70,47,127,121,7,60],⟨37,false,(85797/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [71,49,127,129,18,120,27],⟨157,true,(132281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [71,49,127,129,34,44,124],⟨378,true,(131981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [143,138,47,117,1,119,6],⟨17,true,(191023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,2,4,true⟩) [75,50,47,146,30,134,71],⟨247,false,(271497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [76,136,49,48,42,45,137],⟨367,true,(130513/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,2,false⟩) [78,50,49,130,132,133,87],⟨127,true,(22751/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [141,3,15],⟨16,true,(18719/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [129,150,25],⟨124,true,(22801/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [48,25,145],⟨145,true,(318281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,149],⟨237,true,(316513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [39,142,92],⟨289,true,(375301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [146,47,50],⟨389,true,(317981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [84,153,18,20,63],⟨135,true,(36837/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [30,18,31,152,62],⟨245,true,(192013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [35,50,155,47,75],⟨279,true,(136833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,22,10,147,32,144],⟨126,true,(110051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 5)) [158,22,153,154,18,43,63],⟨357,true,(14469/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 8 9)) [34,49,156,129,155,43,70],⟨478,true,(6321/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [84,50,23,122,87,146,70],⟨178,true,(167463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,47,7,29,1,159,62],⟨79,true,(78291/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [39,160,28],⟨128,true,(296051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [162,25,163],⟨148,true,(361599/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [122,148],⟨248,true,(33837/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [152],⟨234,false,(27199/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [51,18,9,3,164,29,159],⟨579,true,(105911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,39,28,160,23,35,156],⟨369,true,(334811/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,7,9,false⟩) [64,39,28,160,29,159,50],⟨679,true,(19661/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [98,43,25,22,62,168],⟨237,false,(575147/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [172,149,38,32,18,157,145],⟨156,true,(7131/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [172,149,38,32,35,159],⟨269,true,(134343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [70,170,174,32,70],⟨369,false,(629341/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,3,true⟩) [70,47,159,154,7,60],⟨37,false,(85727/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [71,49,159,129,18,153,27],⟨157,true,(3321/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [71,49,159,129,34,44,156],⟨378,true,(66201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,2,5,false⟩) [74,169,47,161,68,101],⟨257,false,(598023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [175,171,47,149,1,151,6],⟨17,true,(38299/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,2,4,true⟩) [75,50,47,178,30,167,71],⟨247,false,(271481/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [76,169,49,48,42,45,170],⟨367,true,(5223/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,2,false⟩) [78,50,49,162,152,165,87],⟨127,true,(114157/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [173,3,15],⟨16,true,(4689/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [129,183,25],⟨124,true,(57103/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [48,25,177],⟨145,true,(7971/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,182],⟨237,true,(12663/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [39,174,92],⟨289,true,(93889/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [178,47,50],⟨389,true,(159201/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [84,186,18,20,63],⟨135,true,(184457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [165,186,18,166,63],⟨158,true,(145571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [35,50,188,47,75],⟨279,true,(27373/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,22,10,180,32,176],⟨126,true,(22041/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 8 9)) [34,49,189,129,188,43,70],⟨478,true,(10123/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,47,7,29,1,192,62],⟨79,true,(31321/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [39,193,28],⟨128,true,(59241/200000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [122,181],⟨248,true,(135357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [185],⟨234,false,(67897/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [51,18,9,3,195,29,192],⟨579,true,(52959/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,2,4,true⟩) [54,191,16,3,57,63,197],⟨245,false,(154433/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,39,28,193,23,35,189],⟨369,true,(334879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,7,9,false⟩) [64,39,28,193,29,192,50],⟨679,true,(98309/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [98,43,25,22,62,198],⟨237,false,(71877/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [203,182,38,32,18,190,177],⟨156,true,(22847/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [203,182,38,32,87,23,29],⟨169,true,(141941/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [203,182,38,32,35,192],⟨269,true,(134379/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [70,201,206,32,70],⟨369,false,(125861/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,3,true⟩) [70,47,192,187,7,60],⟨37,false,(34289/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [71,49,192,129,18,186,27],⟨157,true,(33237/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [71,49,192,129,34,44,189],⟨378,true,(33119/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [207,202,47,182,1,184,6],⟨17,true,(191591/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [76,199,49,48,42,45,201],⟨367,true,(16323/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,2,false⟩) [78,50,49,194,185,196,87],⟨127,true,(228439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [204,3,15],⟨16,true,(60047/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [129,213,25],⟨124,true,(456949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [48,25,209],⟨145,true,(79737/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,212],⟨237,true,(39573/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [39,206,92],⟨289,true,(46949/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [210,47,50],⟨389,true,(79619/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [49,140,202],⟨469,true,(290171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [84,216,18,20,63],⟨135,true,(184509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [35,50,218,47,75],⟨279,true,(13687/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 3 8 9)) [14,205,219,214,85,28,61],⟨136,true,(21597/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,22,10,211,32,208],⟨126,true,(6889/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 8 9)) [34,49,219,129,218,43,70],⟨478,true,(20249/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,47,7,29,1,222,62],⟨79,true,(156609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [39,224,28],⟨128,true,(9257/31250)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [215],⟨234,false,(543051/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [51,18,9,3,226,29,222],⟨579,true,(105919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,32,223,224,51,52],⟨16,false,(370433/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,9,false⟩) [62,32,223,224,94,65],⟨169,false,(492299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,39,28,224,23,35,219],⟨369,true,(33489/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [98,43,25,22,62,228],⟨237,false,(143749/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,3,false⟩) [233,212,38,32,62,22],⟨136,false,(472729/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [233,212,38,32,18,221,209],⟨156,true,(114261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [233,212,38,32,87,23,29],⟨169,true,(17743/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [233,212,38,32,35,222],⟨269,true,(26877/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [70,232,237,32,70],⟨369,false,(629299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,3,true⟩) [70,47,222,217,7,60],⟨37,false,(27431/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [71,49,222,129,18,216,27],⟨157,true,(132969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [71,49,222,129,34,44,219],⟨378,true,(132489/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [238,202,47,212,1,214,6],⟨17,true,(191613/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [76,229,49,48,42,45,232],⟨367,true,(65293/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,2,false⟩) [78,50,49,225,215,227,87],⟨127,true,(114229/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [235,3,15],⟨16,true,(300261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [129,244,25],⟨124,true,(57121/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [48,25,240],⟨145,true,(318969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [32,38,243],⟨237,true,(158293/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [39,237,92],⟨289,true,(187799/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [241,47,50],⟨389,true,(318489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [49,48,229],⟨459,true,(291919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [84,247,18,20,63],⟨135,true,(4613/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [35,50,249,47,75],⟨279,true,(136871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 3 8 9)) [14,236,250,245,85,28,61],⟨136,true,(172789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,22,10,242,32,239],⟨126,true,(27557/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 8 9)) [34,49,250,129,249,43,70],⟨478,true,(1582/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [84,50,23,122,87,241,70],⟨178,true,(167567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [39,255,28],⟨128,true,(74057/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [129,253,49],⟨249,true,(365381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [246],⟨234,false,(67879/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [230,235,15,3,53,66],⟨145,false,(668687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,32,254,255,51,52],⟨16,false,(11576/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [98,43,25,22,62,260],⟨237,false,(574993/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,9),7,1,6,true⟩) [65,47,29,22,234,231],⟨167,false,(202311/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,5,true⟩) [261,48,240,25,261],⟨157,false,(482687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [263,243,38,32,18,252,240],⟨156,true,(114267/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [263,243,38,32,87,23,29],⟨169,true,(28389/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,3,true⟩) [70,47,253,248,7,60],⟨37,false,(685773/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [71,49,253,129,18,247,27],⟨157,true,(132973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [71,49,253,129,34,44,250],⟨378,true,(132491/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [238,202,47,243,1,245,6],⟨17,true,(191617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,2,false⟩) [78,50,49,256,246,258,87],⟨127,true,(228461/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [266,3,15],⟨16,true,(300267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [129,272,25],⟨124,true,(456971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [48,25,269],⟨145,true,(318973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [270,47,50],⟨389,true,(318491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [84,275,18,20,63],⟨135,true,(92261/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [30,18,31,274,62],⟨245,true,(192381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 3 8 9)) [14,267,276,273,85,28,61],⟨136,true,(21599/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,38,22,10,271,32,268],⟨126,true,(110229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 2 3)) [0,270,7,257,1,122,62],⟨78,true,(299261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [84,50,23,122,87,270,70],⟨178,true,(10473/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [39,280,28],⟨128,true,(296229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [274],⟨234,false,(543029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [51,18,9,3,281,282,122],⟨578,true,(24741/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,9,false⟩) [262,266,15,3,55,231],⟨159,false,(416373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,32,279,280,51,52],⟨16,false,(740863/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,39,28,280,23,35,276],⟨369,true,(334893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [98,43,25,22,62,284],⟨237,false,(35937/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,9,false⟩) [261,48,269,25,67,286],⟨179,false,(174129/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [289,243,38,32,58,268],⟨67,false,(624133/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [289,243,38,32,18,277,269],⟨156,true,(28567/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [289,243,38,32,35,253],⟨269,true,(67193/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [289,243,38,32,284,106],⟨346,false,(214949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,7,8,false⟩) [289,243,38,32,72,270],⟨678,false,(95933/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,true⟩) [70,288,293,32,56,59],⟨26,false,(519063/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,true⟩) [70,288,293,32,62,94],⟨126,false,(1691/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [70,288,293,32,70],⟨369,false,(314649/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [71,49,253,129,18,275,27],⟨157,true,(66487/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [71,49,253,129,34,44,276],⟨378,true,(33123/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,0,1,true⟩) [298,202,47,243,1,273,6],⟨17,true,(95809/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,2,false⟩) [78,50,49,256,274,283,87],⟨127,true,(114231/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [292,3,15],⟨16,true,(75067/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [287,3,15],⟨156,false,(554863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [129,302,25],⟨124,true,(114243/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [48,25,299],⟨145,true,(159487/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [39,293,92],⟨289,true,(375599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [300,47,50],⟨389,true,(79623/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 8 9)) [34,49,308,129,307,43,70],⟨478,true,(101249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,7,8,9))) [309,49,50],⟨489,true,(287249/1000000)⟩⟩]

def recordsRootppppmppmmppm : Array Endpoint := recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 232

private theorem areaRootppppmppmmppmSlice0 :
    runArea tableRootppppmppmmppm (seedRecords seedsRootppppmppmmppm) ((stepsRootppppmppmmppm.drop 0).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 20) := by decide +kernel

private theorem areaRootppppmppmmppmSlice1 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 20) ((stepsRootppppmppmmppm.drop 20).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 40) := by decide +kernel

private theorem areaRootppppmppmmppmSlice2 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 40) ((stepsRootppppmppmmppm.drop 40).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 60) := by decide +kernel

private theorem areaRootppppmppmmppmSlice3 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 60) ((stepsRootppppmppmmppm.drop 60).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 80) := by decide +kernel

private theorem areaRootppppmppmmppmSlice4 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 80) ((stepsRootppppmppmmppm.drop 80).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 100) := by decide +kernel

private theorem areaRootppppmppmmppmSlice5 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 100) ((stepsRootppppmppmmppm.drop 100).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 120) := by decide +kernel

private theorem areaRootppppmppmmppmSlice6 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 120) ((stepsRootppppmppmmppm.drop 120).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 140) := by decide +kernel

private theorem areaRootppppmppmmppmSlice7 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 140) ((stepsRootppppmppmmppm.drop 140).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 160) := by decide +kernel

private theorem areaRootppppmppmmppmSlice8 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 160) ((stepsRootppppmppmmppm.drop 160).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 180) := by decide +kernel

private theorem areaRootppppmppmmppmSlice9 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 180) ((stepsRootppppmppmmppm.drop 180).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 200) := by decide +kernel

private theorem areaRootppppmppmmppmSlice10 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 200) ((stepsRootppppmppmmppm.drop 200).take 20) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 220) := by decide +kernel

private theorem areaRootppppmppmmppmSlice11 :
    runArea tableRootppppmppmmppm (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 220) ((stepsRootppppmppmmppm.drop 220).take 12) =
      some (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 232) := by decide +kernel

theorem recordsRootppppmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppm) : RecordsHold A recordsRootppppmppmmppm := by
  have hsigns := signsRootppppmppmmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmmppm_sound S hp) (ancestorsRootppppmppmmppm_sound S hp) seedsRootppppmppmmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 20) :=
    S.run_area hsigns hbase areaRootppppmppmmppmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 40) :=
    S.run_area hsigns h0 areaRootppppmppmmppmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 60) :=
    S.run_area hsigns h1 areaRootppppmppmmppmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 80) :=
    S.run_area hsigns h2 areaRootppppmppmmppmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 100) :=
    S.run_area hsigns h3 areaRootppppmppmmppmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 120) :=
    S.run_area hsigns h4 areaRootppppmppmmppmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 140) :=
    S.run_area hsigns h5 areaRootppppmppmmppmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 160) :=
    S.run_area hsigns h6 areaRootppppmppmmppmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 180) :=
    S.run_area hsigns h7 areaRootppppmppmmppmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 200) :=
    S.run_area hsigns h8 areaRootppppmppmmppmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 220) :=
    S.run_area hsigns h9 areaRootppppmppmmppmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppppmppmmppm stepsRootppppmppmmppm 232) :=
    S.run_area hsigns h10 areaRootppppmppmmppmSlice11
  exact h11

def factorsRootppppmppmmppm : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.affine 1) [5,7] 305 8 0 2,[((-56868525437841/1000000000000000),[]),((93/125),[0,1]),((-93/125),[1]),((471797/1000000),[1,1]),((528203/1000000),[1,3])]⟩,
   ⟨.barycentric ⟨⟨(1,5,4),7,4,5,true⟩,261,48,25,299,306,0,0⟩,[((-93/1000),[0,3]),((93/1000),[0,4]),((-575687/1000000),[3,5]),((668687/1000000),[3,9]),((575687/1000000),[4]),((-668687/1000000),[4,9]),((668687/1000000),[5,8]),((-668687/1000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,289,243,38,32,0,1,301⟩,[((-12378810227/250000000000),[]),((-93/1000),[0]),((-65293/500000),[0,1]),((35937/62500),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,70,47,253,248,0,1,6⟩,[((-14425539937473/500000000000000),[]),((-136871/1000000),[0]),((-93/1000),[0,1]),((428341832661/500000000000),[0,8]),((-158293/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(3,9,6),7,0,1,true⟩,298,202,243,47,1,6,303⟩,[((-28588479/1000000000),[]),((-98309/1000000),[0]),((-93/1000),[0,6]),((314649/500000),[0,8]),((-65293/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(3,9,8),7,0,1,true⟩,75,50,300,47,1,6,5⟩,[((-18984479380491/500000000000000),[]),((-93/1000),[0]),((363380186887/500000000000),[0,8]),((-93/1000),[0,10]),((-33123/250000),[0,12])]⟩,
   ⟨.endpoint (1,2,6) true 297,[((1691/4000),[]),(1,[0,1]),((-1),[0,6]),((-1),[1,7])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 34,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 35,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 32,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,7) true 129,[((-13551/100000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,9) true 259,[((-365381/1000000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,7,8) false 122,[((-288457/1000000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,7,9) true 253,[((-136871/1000000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 307,[((-375599/1000000),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,5,6) false 37,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) true 38,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 39,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 293,[((-67193/500000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,8) true 300,[((-33123/250000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,9) false 47,[((-93/1000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,8,9) false 308,[((-79623/250000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,9) false 288,[((-334893/1000000),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (4,7,9) false 49,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,8,9) false 310,[((-287249/1000000),[]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[10,13]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) false 48,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 251,[((-291919/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) false 140,[((-49431/500000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 220,[((-290171/1000000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 18,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 22,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,9) true 23,[((-279/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,4,7) false 25,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,5) false 306,[((-159487/500000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,6,8) true 28,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 11,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,5) true 13,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,9) false 6,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) false 15,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (7,8,9) false 50,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (5,7,8) false 285,[((-24741/125000),[]),((-1),[4,9]),(1,[4,11]),(1,[5,8]),((-1),[5,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (6,7,9) true 202,[((-98309/1000000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (5,2,3,4,7) true false (.original (.scalar 179)),[((1023/1000),[1]),((-1023/1000),[1,9]),((424977/1000000),[3,5]),((598023/1000000),[3,9]),((-424977/1000000),[4]),((424977/1000000),[4,9]),((-424977/1000000),[5,8]),((-598023/1000000),[8])]⟩,
   ⟨.pentagon (8,3,4,7,2) true true (.original (.scalar 72)),[((53013461409/125000000000),[1,2]),((-53013461409/125000000000),[1,11]),((-1023/1000),[2,8]),((74861538591/125000000000),[2,10]),((1023/1000),[8,11]),((1023/1000),[9]),((-1023/1000),[9,10]),((-74861538591/125000000000),[11])]⟩,
   ⟨.pentagon (4,7,2,8,3) true false (.original (.scalar 106)),[((-1591/2500),[]),((1591/2500),[2,3]),((-1023/1000),[2,8]),((1933/5000),[2,10]),((-1591/2500),[3,11]),((1023/1000),[8,11]),((1023/1000),[9]),((-1023/1000),[9,10]),((1591/2500),[10]),((-1933/5000),[11])]⟩,
   ⟨.pentagon (4,7,2,8,3) true true (.original (.scalar 73)),[((-64138008757/125000000000),[]),((64138008757/125000000000),[2,3]),((-64138008757/125000000000),[2,8]),((63736991243/125000000000),[3,9]),((-1023/1000),[3,11]),((-63736991243/125000000000),[8]),((1023/1000),[8,11]),((64138008757/125000000000),[9]),((-1023/1000),[9,10]),((1023/1000),[10])]⟩,
   ⟨.pentagon (4,7,5,6,3) true true (.original (.scalar 294)),[((-296551/500000),[]),((296551/500000),[2,3]),((-296551/500000),[2,8]),((-1023/1000),[3,7]),((214949/500000),[3,9]),((1023/1000),[6]),((-1023/1000),[6,9]),((1023/1000),[7,8]),((-214949/500000),[8]),((296551/500000),[9])]⟩,
   ⟨.pentagon (6,8,3,4,7) true false (.original (.scalar 295)),[((159817/250000),[3,7]),((95933/250000),[3,9]),((-1023/1000),[3,11]),((-159817/250000),[6]),((159817/250000),[6,9]),((-159817/250000),[7,8]),((-95933/250000),[8]),((1023/1000),[8,11]),((-1023/1000),[9,10]),((1023/1000),[10])]⟩,
   ⟨.pentagon (8,3,4,7,6) true true (.original (.scalar 295)),[((159817/250000),[2,6]),((-1023/1000),[2,8]),((95933/250000),[2,10]),((-159817/250000),[6,11]),((-159817/250000),[7]),((159817/250000),[7,10]),((1023/1000),[8,11]),((1023/1000),[9]),((-1023/1000),[9,10]),((-95933/250000),[11])]⟩,
   ⟨.pentagon (1,5,2,6,7) true false (.original (.scalar 265)),[((540313/1000000),[0,6]),((-540313/1000000),[0,8]),((1023/1000),[4,7]),((-1023/1000),[4,9]),((-1023/1000),[5,6]),((1023/1000),[5,8]),((482687/1000000),[6,9]),((-482687/1000000),[7,8])]⟩,
   ⟨.pentagon (1,5,2,6,7) true true (.original (.scalar 264)),[((-202311/500000),[0,4]),((1023/1000),[0,6]),((-309189/500000),[0,8]),((1023/1000),[4,7]),((-309189/500000),[4,9]),((-1023/1000),[5,6]),((309189/500000),[5,8])]⟩,
   ⟨.pentagon (5,6,3,4,1) true false (.original (.scalar 304)),[((554863/1000000),[0,3]),((468137/1000000),[0,4]),((-1023/1000),[0,6]),((468137/1000000),[3,5]),((-1023/1000),[3,7]),((-468137/1000000),[4]),((1023/1000),[6])]⟩,
   ⟨.pentagon (5,6,3,7,1) true true (.original (.scalar 265)),[((540313/1000000),[0,4]),((-540313/1000000),[0,6]),((482687/1000000),[4,7]),((-1023/1000),[4,9]),((-482687/1000000),[5,6]),((1023/1000),[5,8]),((1023/1000),[6,9]),((-1023/1000),[7,8])]⟩,
   ⟨.pentagon (1,6,8,7,9) true true (.original (.scalar 290)),[((-174129/500000),[0,6]),((1023/1000),[0,8]),((-337371/500000),[0,12]),((1023/1000),[6,9]),((-337371/500000),[6,13]),((-1023/1000),[7,8]),((337371/500000),[7,12])]⟩,
   ⟨.pentagon (3,7,1,0,2) true false (.original (.scalar 289)),[((-56001/125000),[1,2]),((1023/1000),[1,9])]⟩,
   ⟨.pentagon (9,1,0,2,3) true false (.original (.scalar 65)),[((1023/1000),[0]),((-1023/1000),[0,1]),((271470765393/500000000000),[1,2]),((240029234607/500000000000),[1,13]),((240029234607/500000000000),[2,12]),((-240029234607/500000000000),[13])]⟩,
   ⟨.relation (.quad (0,2,8,1) [5,6] false) true,[((-93/125),[]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.relation (.quad (0,3,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,5,2,8) [6] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,7,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,9]),(1,[5,8]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.quadSupport (2,6,1,0) true (.original (.scalar 296)) [5] (.opposite [5] [5] 12),[((596937/1000000),[0,1]),((519063/1000000),[0,6]),((-596937/1000000),[1,7])]⟩,
   ⟨.quadSupport (2,4,1,5) true (.original (.scalar 200)) [7] (.opposite [] [7] (149/20)),[((-15863/200000),[0,1]),((154433/200000),[0,3]),((-13857/20000),[0,4]),((15863/200000),[1]),((-13857/20000),[3,5]),((13857/20000),[4])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,8,3,4) [7] true (.standard 0),(4,8,9),(3,8,9),(3,4,9),false,false,true,(2697/5000),78,308⟩,[((7818072092503383/25000000000000000),[]),((-2697/5000),[2,3]),((71171996879/100000000000),[2,10]),((-17231996879/100000000000),[2,12]),((55227/250000),[3,11]),((79623/250000),[3,13]),((-55227/250000),[10]),((-49081196879/100000000000),[10,13]),((-71171996879/100000000000),[11]),((49081196879/100000000000),[11,12]),((-79623/250000),[12]),((17231996879/100000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),291,303⟩,[((-46851791911/250000000000),[]),((-398867/1000000),[0,6]),((1023/1000),[0,8]),((75067/250000),[6,9]),((-75067/250000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),296,12⟩,[((-194577513369/1000000000000),[]),((374863/1000000),[1,7]),((-503937/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppmmppm : List Polynomial := factorsRootppppmppmmppm.map PhysicalFactor.polynomial

theorem factorsRootppppmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppm) : ∀ p ∈ polynomialsRootppppmppmmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmmppm_sound S hp) (signsRootppppmppmmppm_sound S hp) (recordsRootppppmppmmppm_sound S hp)
  decide +kernel

def midRootppppmppmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((385893/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((91067/250000),(171459/200000)),((37733/200000),(635977/1000000)),((129987/500000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmmppm : Box := [((528203/1000000),(862187/1000000)),((104617/250000),(862187/1000000)),((93/250),(862187/1000000)),((101071/250000),(862187/1000000)),((107863/1000000),(617011/1000000)),((133117/1000000),(590857/1000000)),((202697/500000),(171459/200000)),((37733/200000),(578661/1000000)),((4678/15625),(716049/1000000)),((509351/1000000),(86261/100000)),((356243/500000),1),((107863/1000000),(274801/500000)),((107863/1000000),(144013/500000)),((417837/500000),1)]

def cutsRootppppmppmmppm : List Cut := [
   ⟨10,12,false,(290629/1000000)⟩,
   ⟨13,3,true,(390793/1000000)⟩,
   ⟨23,11,false,(562277/1000000)⟩,
   ⟨33,0,false,(431993/500000)⟩,
   ⟨28,3,true,(401293/1000000)⟩,
   ⟨40,4,true,(2691/25000)⟩,
   ⟨30,7,false,(156243/250000)⟩,
   ⟨38,5,true,(66521/500000)⟩,
   ⟨35,5,false,(74589/125000)⟩,
   ⟨24,7,false,(590757/1000000)⟩,
   ⟨47,2,false,(431993/500000)⟩,
   ⟨46,1,false,(431993/500000)⟩,
   ⟨70,11,false,(552539/1000000)⟩,
   ⟨71,8,true,(264249/1000000)⟩,
   ⟨72,6,true,(92051/250000)⟩,
   ⟨8,3,false,(431993/500000)⟩,
   ⟨1,8,false,(361689/500000)⟩,
   ⟨2,6,true,(39919/100000)⟩,
   ⟨3,8,true,(7081/25000)⟩,
   ⟨4,8,true,(28973/100000)⟩,
   ⟨5,8,true,(149439/500000)⟩,
   ⟨37,11,true,(2691/25000)⟩,
   ⟨39,12,true,(2691/25000)⟩,
   ⟨10,12,false,(57659/200000)⟩,
   ⟨23,11,false,(5509/10000)⟩,
   ⟨33,0,false,(215593/250000)⟩,
   ⟨28,3,true,(403977/1000000)⟩,
   ⟨40,4,true,(53921/500000)⟩,
   ⟨32,9,true,(508209/1000000)⟩,
   ⟨27,8,false,(89697/125000)⟩,
   ⟨38,5,true,(133117/1000000)⟩,
   ⟨35,5,false,(59147/100000)⟩,
   ⟨24,7,false,(580273/1000000)⟩,
   ⟨47,2,false,(215593/250000)⟩,
   ⟨46,1,false,(215593/250000)⟩,
   ⟨70,11,false,(550741/1000000)⟩,
   ⟨8,3,false,(215593/250000)⟩,
   ⟨2,6,true,(202489/500000)⟩,
   ⟨5,8,true,(299343/1000000)⟩,
   ⟨37,11,true,(53921/500000)⟩,
   ⟨39,12,true,(53921/500000)⟩,
   ⟨10,12,false,(288051/1000000)⟩,
   ⟨23,11,false,(109947/200000)⟩,
   ⟨33,0,false,(215551/250000)⟩,
   ⟨28,3,true,(202129/500000)⟩,
   ⟨40,4,true,(107863/1000000)⟩,
   ⟨32,9,true,(101823/200000)⟩,
   ⟨27,8,false,(143241/200000)⟩,
   ⟨35,5,false,(118183/200000)⟩,
   ⟨24,7,false,(578789/1000000)⟩,
   ⟨47,2,false,(215551/250000)⟩,
   ⟨46,1,false,(215551/250000)⟩,
   ⟨8,3,false,(215551/250000)⟩,
   ⟨2,6,true,(25317/62500)⟩,
   ⟨5,8,true,(4678/15625)⟩,
   ⟨37,11,true,(107863/1000000)⟩,
   ⟨39,12,true,(107863/1000000)⟩,
   ⟨10,12,false,(144013/500000)⟩,
   ⟨23,11,false,(274807/500000)⟩,
   ⟨33,0,false,(862187/1000000)⟩,
   ⟨28,3,true,(101071/250000)⟩,
   ⟨32,9,true,(509329/1000000)⟩,
   ⟨18,6,true,(405231/1000000)⟩,
   ⟨27,8,false,(22377/31250)⟩,
   ⟨35,5,false,(590857/1000000)⟩,
   ⟨24,7,false,(578687/1000000)⟩,
   ⟨47,2,false,(862187/1000000)⟩,
   ⟨46,1,false,(862187/1000000)⟩,
   ⟨8,3,false,(862187/1000000)⟩,
   ⟨23,11,false,(274801/500000)⟩,
   ⟨32,9,true,(509351/1000000)⟩,
   ⟨18,6,true,(202683/500000)⟩,
   ⟨27,8,false,(716049/1000000)⟩,
   ⟨24,7,false,(578661/1000000)⟩,
   ⟨18,6,true,(202697/500000)⟩]

theorem midRootppppmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppm) : midRootppppmppmmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmppm) : boxRootppppmppmmppm.Holds x := by
  have hb := midRootppppmppmmppm_sound S hp
  have hf := factorsRootppppmppmmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(215593/250000)),((104617/250000),(431993/500000)),((93/250),(431993/500000)),((403977/1000000),(431993/500000)),((53921/500000),(617011/1000000)),((133117/1000000),(59147/100000)),((39919/100000),(171459/200000)),((37733/200000),(590757/1000000)),((149439/500000),(89697/125000)),((508209/1000000),(86261/100000)),((356243/500000),1),((2691/25000),(5509/10000)),((2691/25000),(57659/200000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmmppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(862187/1000000)),((104617/250000),(215551/250000)),((93/250),(215551/250000)),((101071/250000),(215551/250000)),((107863/1000000),(617011/1000000)),((133117/1000000),(118183/200000)),((405231/1000000),(171459/200000)),((37733/200000),(578789/1000000)),((4678/15625),(22377/31250)),((509329/1000000),(86261/100000)),((356243/500000),1),((107863/1000000),(274807/500000)),((107863/1000000),(144013/500000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmppmmppm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((528203/1000000),(862187/1000000)),((104617/250000),(862187/1000000)),((93/250),(862187/1000000)),((101071/250000),(862187/1000000)),((107863/1000000),(617011/1000000)),((133117/1000000),(590857/1000000)),((202697/500000),(171459/200000)),((37733/200000),(578661/1000000)),((4678/15625),(716049/1000000)),((509351/1000000),(86261/100000)),((356243/500000),1),((107863/1000000),(274801/500000)),((107863/1000000),(144013/500000)),((417837/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmppmmppm.drop 64).take 11) (by decide +kernel)
  exact b2

def combinationRootppppmppmmppm : Combination := ⟨[.coordinate 10 false,.coordinate 13 false,.coordinate 0 true,.coordinate 3 true,.coordinate 6 true,.physical 46,.coordinate 10 true,.physical 45,.coordinate 13 true,.coordinate 1 false,.physical 47,.coordinate 5 false,.coordinate 6 false,.coordinate 7 false,.coordinate 8 false,.coordinate 9 false,.coordinate 12 false,.coordinate 1 true,.coordinate 5 true,.coordinate 11 false,.coordinate 4 false,.coordinate 2 true,.coordinate 8 true,.coordinate 12 true,.coordinate 0 false,.coordinate 4 true,.coordinate 7 true,.coordinate 2 false,.coordinate 9 true,.coordinate 11 true,.coordinate 3 false,.physical 39,.physical 9,.physical 16,.physical 10,.physical 23,.physical 26,.physical 31,.physical 19,.physical 30,.physical 6,.physical 11,.physical 14,.physical 21,.physical 25,.physical 34,.physical 20,.physical 15,.physical 44,.physical 42,.physical 32,.physical 18,.physical 29,.physical 27,.physical 38,.physical 36,.physical 22,.physical 17,.physical 43,.physical 12,.physical 41,.physical 0,.physical 68,.physical 62,.physical 63,.physical 69,.physical 64,.physical 65,.physical 66,.physical 67,.physical 7,.physical 8,.physical 61,.physical 60,.physical 55,.physical 56,.physical 57,.physical 58,.physical 59,.physical 48,.physical 49,.physical 50,.physical 51,.physical 52,.physical 53,.physical 54],
   [(16,[0,1]),
    (5,[0,2,2]),
    (54,[0,2,3]),
    (2,[2,4,5]),
    (25,[2,6,7]),
    (16,[2,7,8]),
    (3,[2,9,10]),
    (13,[2,7,9]),
    (4,[0,2,11]),
    (18,[2,10,12]),
    (11,[2,7,13]),
    (1,[2,7,14]),
    (1,[0,2,15]),
    (5,[0,2,10]),
    (3,[2,7,16]),
    (3,[17,18,19]),
    (1,[5,17,18]),
    (7,[1,17,20]),
    (2,[5,13,17]),
    (3,[0,21,22]),
    (33,[21,23,24]),
    (8,[15,21,23]),
    (4,[0,12,21]),
    (4,[0,1,21]),
    (1,[3,5,18]),
    (9,[1,3,20]),
    (4,[24,25,26]),
    (2,[25,26,27]),
    (1,[0,25,28]),
    (18,[7,25,28]),
    (5,[5,25,28]),
    (5,[25,27,29]),
    (25,[15,25,29]),
    (1,[10,12,25]),
    (5,[10,15,25]),
    (8,[7,18,28]),
    (12,[9,18,29]),
    (6,[10,18,23]),
    (4,[7,18,27]),
    (2,[10,12,18]),
    (2,[7,10,18]),
    (18,[4,10,22]),
    (1,[4,10,30]),
    (1,[0,4,10]),
    (17,[4,5,10]),
    (3,[0,26,28]),
    (16,[23,26,27]),
    (4,[19,23,26]),
    (2,[10,26,30]),
    (4,[0,1,26]),
    (2,[10,22,29]),
    (64,[10,22,30]),
    (2,[10,20,22]),
    (73,[0,1,22]),
    (13,[0,28,29]),
    (61,[0,23,28]),
    (2,[0,27,28]),
    (80,[0,28,30]),
    (5,[0,11,28]),
    (4,[7,13,28]),
    (2,[0,7,28]),
    (35,[7,19,28]),
    (5,[5,7,28]),
    (27,[6,15,29]),
    (23,[6,15,23]),
    (11,[1,6,14]),
    (6,[5,6,10]),
    (10,[9,29,29]),
    (30,[19,23,29]),
    (13,[5,23,29]),
    (3,[9,12,29]),
    (24,[9,15,29]),
    (11,[15,29,30]),
    (1,[10,29,30]),
    (2,[5,29,30]),
    (7,[5,12,29]),
    (30,[0,1,29]),
    (42,[19,23,23]),
    (9,[0,23,27]),
    (40,[15,19,23]),
    (42,[0,1,23]),
    (4,[10,10,23]),
    (27,[5,10,23]),
    (1,[5,7,8]),
    (2,[1,24,30]),
    (8,[15,20,24]),
    (2,[1,20,24]),
    (3,[1,14,24]),
    (1,[0,1,24]),
    (4,[7,19,24]),
    (31,[10,16,24]),
    (4,[1,9,11]),
    (16,[0,1,9]),
    (8,[7,9,19]),
    (9,[7,15,27]),
    (4,[10,20,30]),
    (3,[1,11,30]),
    (2,[10,15,30]),
    (2,[1,16,30]),
    (2,[10,16,30]),
    (19,[1,14,20]),
    (2,[10,16,20]),
    (5,[7,11,13]),
    (1,[7,11,14]),
    (1,[0,10,11]),
    (1,[0,5,11]),
    (21,[7,11,19]),
    (1,[10,12,14]),
    (2,[0,1,12]),
    (6,[1,5,12]),
    (29,[1,13,14]),
    (7,[0,5,13]),
    (1,[1,7,13]),
    (10,[5,7,13]),
    (7,[0,10,14]),
    (29,[1,14,19]),
    (17,[10,14,16]),
    (1,[10,10,14]),
    (11,[0,1,15]),
    (3,[10,15,16]),
    (5,[7,10,15]),
    (4,[1,7,19]),
    (98,[21,31]),
    (8,[25,31]),
    (2,[6,31]),
    (64,[24,31]),
    (6,[11,31]),
    (3,[12,31]),
    (13,[13,31]),
    (20,[19,31]),
    (12,[16,31]),
    (11,[23,32]),
    (10,[29,33]),
    (7,[25,34]),
    (23,[13,34]),
    (11,[0,34]),
    (42,[23,35]),
    (13,[14,35]),
    (6,[18,36]),
    (5,[5,36]),
    (1,[9,37]),
    (14,[30,37]),
    (4,[1,37]),
    (31,[38]),
    (36,[8,38]),
    (6,[24,38]),
    (6,[9,38]),
    (3,[30,38]),
    (1,[20,38]),
    (5,[11,38]),
    (9,[14,38]),
    (17,[15,38]),
    (3,[16,38]),
    (6,[5,39]),
    (9,[1,40]),
    (20,[41]),
    (16,[17,41]),
    (1,[3,41]),
    (1,[25,41]),
    (5,[18,41]),
    (15,[22,41]),
    (13,[28,41]),
    (5,[6,41]),
    (6,[16,41]),
    (1,[25,42]),
    (1,[18,43]),
    (13,[23,43]),
    (2,[23,44]),
    (6,[5,44]),
    (38,[45]),
    (17,[17,45]),
    (1,[3,45]),
    (28,[28,45]),
    (82,[6,45]),
    (19,[29,45]),
    (7,[23,45]),
    (19,[20,45]),
    (29,[13,45]),
    (6,[22,46]),
    (25,[29,46]),
    (8,[29,47]),
    (3,[10,47]),
    (7,[10,48]),
    (87,[49]),
    (29,[26,49]),
    (8,[28,49]),
    (40,[29,49]),
    (2,[24,49]),
    (5,[27,49]),
    (6,[11,49]),
    (22,[50]),
    (2,[2,50]),
    (18,[17,50]),
    (3,[21,50]),
    (64,[3,50]),
    (8,[28,50]),
    (74,[6,50]),
    (4,[20,50]),
    (5,[11,50]),
    (28,[12,50]),
    (13,[13,50]),
    (18,[16,50]),
    (35,[51]),
    (31,[2,51]),
    (23,[21,51]),
    (2,[6,51]),
    (3,[8,51]),
    (5,[11,51]),
    (25,[19,51]),
    (6,[16,51]),
    (9,[18,52]),
    (20,[53]),
    (2,[2,53]),
    (12,[17,53]),
    (16,[21,53]),
    (1,[3,53]),
    (28,[28,53]),
    (2,[8,53]),
    (34,[13,53]),
    (27,[19,53]),
    (8,[17,54]),
    (5,[3,54]),
    (5,[13,54]),
    (13,[14,54]),
    (8,[15,54]),
    (5,[19,54]),
    (30,[55]),
    (2,[2,55]),
    (8,[28,55]),
    (4,[8,55]),
    (17,[9,55]),
    (3,[30,55]),
    (1,[20,55]),
    (5,[11,55]),
    (9,[14,55]),
    (3,[16,55]),
    (100,[56]),
    (4,[21,56]),
    (9,[3,56]),
    (6,[4,56]),
    (8,[28,56]),
    (96,[6,56]),
    (1,[24,56]),
    (19,[20,56]),
    (6,[11,56]),
    (1,[16,56]),
    (1,[29,57]),
    (2,[15,58]),
    (19,[18,59]),
    (1,[19,60]),
    (1,[1,60]),
    (1,[1,61]),
    (3,[7,62]),
    (1,[5,63]),
    (12,[7,64]),
    (1,[7,65]),
    (13,[22,66]),
    (2,[2,67]),
    (18,[17,67]),
    (9,[22,67]),
    (4,[29,67]),
    (9,[20,67]),
    (10,[23,68]),
    (6,[15,69]),
    (18,[7,70]),
    (3,[5,70]),
    (29,[28,71]),
    (3,[11,71]),
    (14,[13,71]),
    (3,[7,72]),
    (5,[7,73]),
    (3,[10,74]),
    (33,[15,75]),
    (1,[1,76]),
    (3,[1,77]),
    (2,[0,78]),
    (3,[1,79]),
    (7,[1,80]),
    (1,[5,81]),
    (3,[5,82]),
    (19,[18,83]),
    (3,[10,84]),
    (11,[1,85]),
    (1,[5,85])]⟩

theorem terminalRootppppmppmmppm_checked : combinationRootppppmppmmppm.check polynomialsRootppppmppmmppm boxRootppppmppmmppm = true := by decide +kernel

theorem caseRootppppmppmmppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmmppm) : False :=
  Combination.false_of_check (boxRootppppmppmmppm_sound S hp) (factorsRootppppmppmmppm_sound S hp) terminalRootppppmppmmppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
