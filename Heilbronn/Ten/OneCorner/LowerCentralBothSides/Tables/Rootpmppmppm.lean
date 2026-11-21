module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmppmpp

/-! Exact signed and affine deductions for rootpmppmppm. -/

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

def pathRootpmppmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) true,Bracket.fact (6,8,9) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (3,6,9) false]

def inputRootpmppmppm : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((165529/1000000),(599663/1000000)),((154571/1000000),(542049/1000000)),((47067/125000),(171459/200000)),((508267/1000000),(430813/500000)),((3022/15625),(129663/200000)),((85999/250000),(181247/250000)),((792103/1000000),1),((21703/200000),(271639/500000)),((53073/500000),(227731/500000)),((420209/500000),1)]

theorem inputRootpmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmppm) : inputRootpmppmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmppm) (by decide +kernel) hp))) (boxRootpmppmpp_sound S (scope_sound (earlier := pathRootpmppmpp) (later := pathRootpmppmppm) (by decide +kernel) hp))
  exact b₀

def traceRootpmppmppm : List SignStep := [
   .box (0,6,8) false (63149697509/1000000000000),
   .box (0,6,9) true (18997567291/250000000000),
   .box (0,7,8) false (39867506491/500000000000),
   .box (1,3,5) false (20570243/500000000),
   .box (1,4,5) false (-112961964717/1000000000000),
   .box (2,3,5) true (47616010463/1000000000000),
   .box (3,5,9) false (-1776303901/50000000000),
   .box (4,5,8) true (-46342017/7812500000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (77664520747/125000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true)]

def tableRootpmppmppm : List SFact := conclusions (initial ++ pathRootpmppmppm) traceRootpmppmppm

theorem signsRootpmppmppm_checked :
    replaySigns inputRootpmppmppm (initial ++ pathRootpmppmppm) traceRootpmppmppm = some tableRootpmppmppm := by decide +kernel

theorem signsRootpmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmppm) : AllHold (SFact.Holds V) tableRootpmppmppm :=
  S.stage_signs hp (inputRootpmppmppm_sound S hp) signsRootpmppmppm_checked

def seedsRootpmppmppm : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.floor (0,1,4) false,(142293249/500000000)),
   (.floor (0,1,7) false,(524317/3906250)),
   (.cost (0,1,8) false [5,7],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.floor (0,2,6) true,(53173368739/250000000000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(174822160627/500000000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.floor (0,3,9) true,(247390092837/500000000000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(104511339/250000000)),
   (.floor (1,2,4) true,(102776870163/250000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨128,true,(61493/200000)⟩ 2,(61493/200000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,9) true [6],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,8) true [7],(279/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(71499/500000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6],(279/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 3,(113207/1000000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,8,9) false [6],(279/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,7,8) false [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(93857573537/125000000000)),
   (.cap (0,1,3) false .box,(219037/250000)),
   (.cap (0,1,6) false .box,(37555864983/50000000000)),
   (.cap (0,1,8) false .box,(219037/250000)),
   (.cap (0,1,9) false .box,(49881515047/125000000000)),
   (.cap (0,3,9) true .box,(120064211/125000000)),
   (.cap (0,8,9) true .box,(98848156681/100000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 4,(721/1000)),
   (.cap (1,2,4) true .box,(428501/500000)),
   (.cap (1,2,6) true .box,(186260076841/250000000000)),
   (.cap (1,3,4) true .box,(145488661/250000000)),
   (.cap (1,3,8) false .box,(26989564827/40000000000)),
   (.cap (1,3,9) true .box,(113164691/250000000)),
   (.cap (1,8,9) true .box,(57266616907/100000000000)),
   (.cap (2,5,8) false .box,(113293497849/250000000000)),
   (.cap (2,7,8) false .box,(67984233537/125000000000)),
   (.cap (3,4,7) true .box,(130765064933/250000000000)),
   (.cap (3,4,9) true .box,(123589368709/250000000000)),
   (.cap (3,5,6) false .box,(272068925951/500000000000)),
   (.cap (3,7,9) false .box,(282665287571/500000000000))]

def ancestorsRootpmppmppm : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 124,
   recordAt recordsRootpmppmpp 76,
   recordAt recordsGlobalFinal 142,
   recordAt recordsRootpmppmpp 37]

theorem seedsRootpmppmppm_checked :
    (seedsRootpmppmppm.all (fun (b,v) => b.check inputRootpmppmppm tableRootpmppmppm ancestorsRootpmppmppm v)) = true := by decide +kernel

theorem ancestorsRootpmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmppm) : RecordsHold A ancestorsRootpmppmppm := by
  intro i hi
  have h : i < 5 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmppm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmppm) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsRootpmppmpp_sound S (scope_sound (earlier := pathRootpmppmpp) (later := pathRootpmppmppm) (by decide +kernel) hp)) 76
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmppm) (by decide +kernel) hp)) 142
  · exact S.area_record (recordsRootpmppmpp_sound S (scope_sound (earlier := pathRootpmppmpp) (later := pathRootpmppmppm) (by decide +kernel) hp)) 37

def stepsRootpmppmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,3,4) 6)) [62,41,25],⟨146,false,(79191/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,9) 6)) [64,45,25],⟨169,false,(266659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,9) 6)) [71,44,45],⟨679,false,(379331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [46,0,26,14,57],⟨138,true,(247151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [38,25,45,18,64],⟨236,true,(143209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [46,25,45,75,64],⟨368,true,(108099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,22,13,53],⟨278,true,(131307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,21,16,18,13,20,52],⟨357,true,(97853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,46,2,15,34,58],⟨137,true,(49597/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 1 3 8)) [0,51,14,33,3,45,63],⟨69,true,(21293/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,22,45,63],⟨269,true,(7051/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [80,53,2],⟨37,false,(642729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [79,12,16],⟨37,true,(283853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [78,21,34],⟨128,true,(317307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [76,82,45],⟨239,true,(13961/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [77,45,51],⟨389,true,(294099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,9,1) [5,6,7] false)) [56],⟨39,true,(24917/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,2,0,16,83],⟨15,true,(749/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [87,0,26,14,57],⟨138,true,(258061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [86,25,45,18,64],⟨236,true,(39399/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [87,25,45,90,64],⟨368,true,(56721/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,85,84,53],⟨278,true,(136199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,21,16,18,84,20,52],⟨357,true,(49227/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,87,2,88,34,58],⟨137,true,(113301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,85,45,63],⟨269,true,(28543/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,89],⟨12,true,(3823/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [95,53,2],⟨37,false,(314311/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [94,12,16],⟨37,true,(142227/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [93,21,34],⟨128,true,(322199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [91,96,45],⟨239,true,(11399/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [92,45,51],⟨389,true,(149721/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,2,0,16,98],⟨15,true,(122529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,95,97,59],⟨17,true,(68789/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [102,0,26,14,57],⟨138,true,(261921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [101,25,45,18,64],⟨236,true,(160831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [102,25,45,105,64],⟨368,true,(115333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,100,99,53],⟨278,true,(27601/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,21,16,18,99,20,52],⟨357,true,(3079/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,102,104,88,34,58],⟨137,true,(57521/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,100,45,63],⟨269,true,(57423/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,103],⟨12,true,(308529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [110,53,104],⟨37,false,(77941/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [109,12,16],⟨37,true,(17783/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [108,21,34],⟨128,true,(64801/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [106,111,45],⟨239,true,(368677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [107,45,51],⟨389,true,(301333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,104,0,16,113],⟨15,true,(12403/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,110,112,59],⟨17,true,(27749/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [117,0,26,14,57],⟨138,true,(263287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [116,25,45,18,64],⟨236,true,(80817/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [117,25,45,120,64],⟨368,true,(58001/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,115,114,53],⟨278,true,(69309/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,21,16,18,114,20,52],⟨357,true,(49269/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,117,119,88,34,58],⟨137,true,(115661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,115,45,63],⟨269,true,(23019/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,118],⟨12,true,(31003/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [125,53,119],⟨37,false,(310871/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [124,12,16],⟨37,true,(142269/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [123,21,34],⟨128,true,(162309/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [121,126,45],⟨239,true,(369729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [122,45,51],⟨389,true,(151001/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,119,0,16,128],⟨15,true,(124561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,125,127,59],⟨17,true,(139251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [132,0,26,14,57],⟨138,true,(263771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [131,25,45,18,64],⟨236,true,(3237/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [132,25,45,135,64],⟨368,true,(116239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,130,129,53],⟨278,true,(138821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,21,16,18,129,20,52],⟨357,true,(98539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,132,134,88,34,58],⟨137,true,(11591/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,130,45,63],⟨269,true,(5759/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,133],⟨12,true,(310561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [140,53,134],⟨37,false,(620987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [139,12,16],⟨37,true,(284539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [138,21,34],⟨128,true,(324821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [136,141,45],⟨239,true,(37003/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [137,45,51],⟨389,true,(302239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,134,0,16,143],⟨15,true,(31197/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,140,142,59],⟨17,true,(34861/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [147,0,26,14,57],⟨138,true,(131971/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [146,25,45,18,64],⟨236,true,(20239/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [147,25,45,150,64],⟨368,true,(116323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,145,144,53],⟨278,true,(138887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,147,149,88,34,58],⟨137,true,(58001/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,145,45,63],⟨269,true,(14401/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,148],⟨12,true,(77697/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [154,53,149],⟨37,false,(310351/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [153,21,34],⟨128,true,(324887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [151,155,45],⟨239,true,(9253/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [152,45,51],⟨389,true,(302323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,149,0,16,157],⟨15,true,(999/8000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,154,156,59],⟨17,true,(436/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [160,0,26,14,57],⟨138,true,(264003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [159,25,45,18,64],⟨236,true,(16193/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [160,25,45,163,64],⟨368,true,(116353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,158,144,53],⟨278,true,(138909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,160,162,88,34,58],⟨137,true,(116037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,158,45,63],⟨269,true,(115217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,161],⟨12,true,(2487/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [167,53,162],⟨37,false,(620591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [166,21,34],⟨128,true,(324909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [164,168,45],⟨239,true,(370147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [165,45,51],⟨389,true,(302353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,162,0,16,170],⟨15,true,(31227/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,167,169,59],⟨17,true,(139549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [173,0,26,14,57],⟨138,true,(33003/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [172,25,45,18,64],⟨236,true,(10121/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [173,25,45,176,64],⟨368,true,(116363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,171,144,53],⟨278,true,(34729/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,173,175,88,34,58],⟨137,true,(2321/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,171,45,63],⟨269,true,(5761/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,174],⟨12,true,(77727/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [180,53,175],⟨37,false,(620549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [179,21,34],⟨128,true,(81229/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [177,181,45],⟨239,true,(92539/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [178,45,51],⟨389,true,(302363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,175,0,16,183],⟨15,true,(124921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,180,182,59],⟨17,true,(3489/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,8,9⟩)) [176,4,26,3,53],⟨189,true,(124511/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [186,0,26,14,57],⟨138,true,(8251/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [185,25,45,18,64],⟨236,true,(80969/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [186,25,45,190,64],⟨368,true,(116367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,6⟩)) [181,27,47,23,73],⟨249,true,(8593/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,184,144,53],⟨278,true,(69459/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,186,188,88,34,58],⟨137,true,(23211/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 8)) [18,51,37,33,184,45,63],⟨269,true,(115221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,187],⟨12,true,(310921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [195,53,188],⟨37,false,(620533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,8,9))) [189,3,56],⟨89,true,(543969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [194,21,34],⟨128,true,(162459/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [139,195,29],⟨135,true,(153797/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [191,196,45],⟨239,true,(370159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [192,45,51],⟨389,true,(302367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,188,0,16,198],⟨15,true,(62463/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,8⟩)) [14,204,12,3,53],⟨58,true,(3001/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,195,197,59],⟨17,true,(34891/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,8,9⟩)) [37,23,202,200,59],⟨289,true,(202799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [203,0,26,14,57],⟨138,true,(132017/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [203,25,45,208,64],⟨368,true,(7273/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [21,14,34,5,200,144,53],⟨278,true,(138919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 3 6 9)) [25,199,45,3,33,14,64],⟨68,true,(286573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,203,206,88,34,58],⟨137,true,(116057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 8 1 3 6 9)) [25,207,45,200,33,37,64],⟨268,true,(15941/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 3 5 8)) [201,51,43,33,30,45,63],⟨569,true,(48227/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,204],⟨12,true,(155463/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [212,53,206],⟨37,false,(620527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [16,205,49],⟨78,true,(17627/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [210,21,34],⟨128,true,(324919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [209,45,51],⟨389,true,(9449/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,206,0,16,216],⟨15,true,(1952/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,8⟩)) [14,220,12,3,53],⟨58,true,(96033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,212,215,59],⟨17,true,(69783/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,8,9⟩)) [208,4,26,3,53],⟨189,true,(249023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [19,212,21,24,59],⟨147,true,(51081/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [219,0,26,14,57],⟨138,true,(52807/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,8,9⟩)) [219,25,45,225,64],⟨368,true,(116369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,9⟩)) [45,28,25,214,73],⟨356,true,(130943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 1 7 8)) [222,42,34,11,217,24,55],⟨347,true,(70869/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [225,17,14,32,3,44,53],⟨678,true,(118343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [212,53,222],⟨37,false,(24821/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [32,222,17],⟨16,true,(162783/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,7,8))) [34,222,55],⟨78,false,(321791/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [16,221,49],⟨78,true,(282033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [226,45,51],⟨389,true,(302369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,8) 7)) [55,222,233],⟨178,false,(454549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [12,222,0,16,230],⟨15,true,(124929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,8⟩)) [225,231,25,3,53],⟨168,true,(171777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,8,9⟩)) [234,0,26,14,57],⟨138,true,(66009/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [14,35,234,222,88,34,58],⟨137,true,(58029/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 3 7)) [5,34,144,218,9,238,55],⟨237,true,(51587/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 7)) [8,34,17,218,9,237,55],⟨267,true,(55883/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [20,7,236],⟨12,true,(310929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [12,53,236],⟨135,false,(658219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,8))) [55,236,221],⟨158,false,(327593/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [240,59,21],⟨137,false,(105413/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [59,21,239],⟨237,false,(255971/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [241,21,32],⟨126,true,(148883/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [139,239,29],⟨135,true,(307597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,8⟩)) [238,231,25,3,53],⟨168,true,(85889/500000)⟩⟩]

def recordsRootpmppmppm : Array Endpoint := recordsThrough seedsRootpmppmppm stepsRootpmppmppm 178

private theorem areaRootpmppmppmSlice0 :
    runArea tableRootpmppmppm (seedRecords seedsRootpmppmppm) ((stepsRootpmppmppm.drop 0).take 20) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 20) := by decide +kernel

private theorem areaRootpmppmppmSlice1 :
    runArea tableRootpmppmppm (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 20) ((stepsRootpmppmppm.drop 20).take 20) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 40) := by decide +kernel

private theorem areaRootpmppmppmSlice2 :
    runArea tableRootpmppmppm (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 40) ((stepsRootpmppmppm.drop 40).take 20) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 60) := by decide +kernel

private theorem areaRootpmppmppmSlice3 :
    runArea tableRootpmppmppm (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 60) ((stepsRootpmppmppm.drop 60).take 20) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 80) := by decide +kernel

private theorem areaRootpmppmppmSlice4 :
    runArea tableRootpmppmppm (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 80) ((stepsRootpmppmppm.drop 80).take 20) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 100) := by decide +kernel

private theorem areaRootpmppmppmSlice5 :
    runArea tableRootpmppmppm (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 100) ((stepsRootpmppmppm.drop 100).take 20) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 120) := by decide +kernel

private theorem areaRootpmppmppmSlice6 :
    runArea tableRootpmppmppm (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 120) ((stepsRootpmppmppm.drop 120).take 20) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 140) := by decide +kernel

private theorem areaRootpmppmppmSlice7 :
    runArea tableRootpmppmppm (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 140) ((stepsRootpmppmppm.drop 140).take 20) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 160) := by decide +kernel

private theorem areaRootpmppmppmSlice8 :
    runArea tableRootpmppmppm (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 160) ((stepsRootpmppmppm.drop 160).take 18) =
      some (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 178) := by decide +kernel

theorem recordsRootpmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmppm) : RecordsHold A recordsRootpmppmppm := by
  have hsigns := signsRootpmppmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmppmppm_sound S hp) (ancestorsRootpmppmppm_sound S hp) seedsRootpmppmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 20) :=
    S.run_area hsigns hbase areaRootpmppmppmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 40) :=
    S.run_area hsigns h0 areaRootpmppmppmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 60) :=
    S.run_area hsigns h1 areaRootpmppmppmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 80) :=
    S.run_area hsigns h2 areaRootpmppmppmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 100) :=
    S.run_area hsigns h3 areaRootpmppmppmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 120) :=
    S.run_area hsigns h4 areaRootpmppmppmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 140) :=
    S.run_area hsigns h5 areaRootpmppmppmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 160) :=
    S.run_area hsigns h6 areaRootpmppmppmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmppmppm stepsRootpmppmppm 178) :=
    S.run_area hsigns h7 areaRootpmppmppmSlice8
  exact h8

def factorsRootpmppmppm : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.affine 1) [5,7] 19 6 242 1,[((-44243097618321/500000000000000),[]),((93/125),[0,1]),((-93/125),[1]),((153/500),[1,1]),((347/500),[1,3])]⟩,
   ⟨.quadArea (6,9,1,2) false (.original (.scalar 73)) [7] 33 196 247 23,[((-10715553/1000000000),[]),((-449/1000),[0,1]),((449/1000),[0,6]),((266659/1000000),[1,7]),((182341/1000000),[1,13]),((-182341/1000000),[6,13]),((182341/1000000),[7,12])]⟩,
   ⟨.quadArea (5,3,6,1) false (.original (.scalar 70)) [7] 227 248 28 25,[((-25947/1000000),[]),((47568925951/500000000000),[0]),((-272068925951/500000000000),[0,4]),((449/1000),[0,6]),((47568925951/500000000000),[2,4]),((449/1000),[4,7]),((-47568925951/500000000000),[5]),((-449/1000),[5,6])]⟩,
   ⟨.endpoint (2,3,7) true 246,[((255971/500000),[]),((-1),[1,2]),(1,[1,9]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (2,5,8) false 66,[((113293497849/250000000000),[]),(1,[1,5]),((-1),[1,11]),(1,[4,11]),((-1),[5,10])]⟩,
   ⟨.endpoint (1,2,3) true 59,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,3,5) false 243,[((658219/1000000),[]),((-1),[0]),(1,[0,4]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (1,4,6) false 72,[((79191/200000),[]),((-1),[0,3]),(1,[0,6]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (1,7,8) true 235,[((454549/1000000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,5,8) true 244,[((327593/500000),[]),(1,[0,4]),((-1),[0,10]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (1,6,9) true 73,[((266659/1000000),[]),(1,[0,6]),((-1),[0,12]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (6,7,9) false 74,[((379331/1000000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 37,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 40,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 39,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (3,8,9) false 234,[((-302369/1000000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 226,[((-116369/1000000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,9) false 45,[((-93/1000),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (4,6,9) false 47,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,7) true 21,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,5) false 20,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 239,[((-58029/500000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,9) true 26,[((-279/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) true 25,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,9) true 27,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 34,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,5,7) true 29,[((-93/1000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,5,8) true 30,[((-279/1000),[]),((-1),[0,4]),(1,[0,10]),(1,[4,11]),((-1),[5,10])]⟩,
   ⟨.endpoint (1,5,6) true 28,[((-279/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 32,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 249,[((-85889/500000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 10,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,7) true 144,[((-284539/1000000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 12,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,8) false 3,[((-347/500),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,5,7) true 16,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 17,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,7,8) false 49,[((-93/1000),[]),((-1),[4,9]),(1,[4,11]),(1,[5,8]),((-1),[5,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (5,6,7) true 48,[((-93/1000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,9) false 50,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 51,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (4,9,0,2,3) true false (.original (.scalar 69)),[((-132160631291/250000000000),[]),((132160631291/250000000000),[1]),((123589368709/250000000000),[1,2]),((-1023/1000),[1,13]),((132160631291/250000000000),[2,3]),((-1023/1000),[2,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (9,1,0,3,4) true true (.original (.scalar 69)),[((-1023/1000),[0]),((132160631291/250000000000),[0,3]),((123589368709/250000000000),[0,12]),((-1023/1000),[2,12]),((-132160631291/250000000000),[3,13]),((132160631291/250000000000),[12]),((1023/1000),[13])]⟩,
   ⟨.relation (.quad (0,2,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.relation (.quad (0,3,6,7) [5] false) true,[((-449/1000),[]),((-1),[2,6]),(1,[6,9]),(1,[7]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (1,5,2,8) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,5,2,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[1,5]),(1,[1,13])]⟩,
   ⟨.relation (.quad (1,3,4,9) [6] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,4]),(1,[0,12]),(1,[2,4]),((-1),[2,12]),((-1),[5]),(1,[13])]⟩,
   ⟨.relation (.quad (1,7,3,9) [6] false) true,[((-449/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[2,8]),((-1),[2,12]),((-1),[9]),(1,[13])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (3,4,9,7) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,13]),((-1),[8,13]),((-1),[9]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.spread (1,2,3,9) 6 7 1 3 true (1457/250),[((-135501/250000),[]),((-1),[0,1]),(1,[0,6]),((-1),[0,8]),(1,[0,12]),(1,[1,2]),((-1),[2,6]),(1,[2,8]),((-1),[2,12]),(1,[7]),((-1),[9]),(1,[13])]⟩,
   ⟨.quadSupport (2,3,1,0) false (.original (.scalar 59)) [5,7] (.opposite [5] [5,7] (199/10)),[((18507/10000),[0,1]),((-11297/10000),[1,2])]⟩,
   ⟨.quadSupport (0,8,3,1) true (.original (.scalar 55)) [5,7] (.opposite [5,7] [] (139/10)),[((12927/10000),[0]),((-12927/10000),[0,10]),((219037/250000),[2,10]),((-219037/250000),[11])]⟩,
   ⟨.quadSupport (0,6,9,1) true (.original (.scalar 54)) [7] (.standard 0),[((-2697/5000),[0,6]),((2697/5000),[0,12]),((37555864983/50000000000),[6,13]),((-37555864983/50000000000),[7,12])]⟩,
   ⟨.quadSupport (2,8,7,0) false (.original (.scalar 67)) [5] (.opposite [5] [5] 12),[((279/250),[1,9]),((-71515766463/125000000000),[1,11])]⟩,
   ⟨.quadSupport (7,0,8,6) false (.original (.scalar 232)) [5] (.standard 0),[((321791/500000),[6,9]),((-2697/5000),[6,11]),((-321791/500000),[7,8]),((2697/5000),[7,10]),((2697/5000),[8,11]),((-2697/5000),[9,10])]⟩,
   ⟨.quadSupport (2,3,4,1) true (.original (.scalar 59)) [6,7] (.opposite [7] [6] 12),[((721/1000),[]),((-279/250),[0]),((279/250),[0,3]),((79/200),[1]),((-79/200),[1,2]),((-721/1000),[2,3])]⟩,
   ⟨.quadSupport (1,2,4,9) false (.original (.scalar 60)) [7] (.standard 0),[((-158801/500000),[0,1]),((-2697/5000),[0,3]),((428501/500000),[0,12]),((158801/500000),[1,13]),((2697/5000),[3,13]),((-2697/5000),[12])]⟩,
   ⟨.quadSupport (6,1,2,8) false (.original (.scalar 61)) [7] (.opposite [] [7] (149/20)),[((13047576841/250000000000),[0,6]),((-13047576841/250000000000),[0,10]),((-13857/20000),[1,7]),((13857/20000),[1,11]),((-186260076841/250000000000),[6,11]),((186260076841/250000000000),[7,10])]⟩,
   ⟨.quadSupport (1,2,6,9) false (.original (.scalar 61)) [7] (.standard 0),[((-51410076841/250000000000),[0,1]),((-2697/5000),[0,6]),((186260076841/250000000000),[0,12]),((51410076841/250000000000),[1,13]),((2697/5000),[6,13]),((-2697/5000),[7,12])]⟩,
   ⟨.quadSupport (7,3,4,1) true (.original (.scalar 245)) [6] (.opposite [] [6] (149/20)),[((105413/250000),[]),((-13857/20000),[0]),((13857/20000),[0,3]),((-105413/250000),[2,3]),((-135599/500000),[2,8]),((-135599/500000),[3,9]),((135599/500000),[8]),((135599/500000),[9])]⟩,
   ⟨.quadSupport (3,4,1,7) true (.original (.scalar 68)) [6] (.standard 0),[((-4084935067/250000000000),[]),((4084935067/250000000000),[0]),((130765064933/250000000000),[0,3]),((-2697/5000),[0,8]),((4084935067/250000000000),[2,3]),((-2697/5000),[3,9]),((2697/5000),[8])]⟩,
   ⟨.quadSupport (1,8,3,9) true (.original (.scalar 65)) [6] (.opposite [6] [6] 12),[((-54333383093/100000000000),[0]),((54333383093/100000000000),[0,10]),((57266616907/100000000000),[2,10]),((-279/250),[2,12]),((-279/250),[10,13]),((-57266616907/100000000000),[11]),((279/250),[11,12]),((279/250),[13])]⟩,
   ⟨.quadSupport (6,9,1,5) false (.original (.scalar 73)) [7] (.opposite [7] [] (149/20)),[((-13857/20000),[0,4]),((13857/20000),[0,6]),((266659/1000000),[4,7]),((426191/1000000),[4,13]),((-266659/1000000),[5,6]),((-426191/1000000),[5,12]),((-426191/1000000),[6,13]),((426191/1000000),[7,12])]⟩]

def polynomialsRootpmppmppm : List Polynomial := factorsRootpmppmppm.map PhysicalFactor.polynomial

theorem factorsRootpmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmppm) : ∀ p ∈ polynomialsRootpmppmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmppmppm_sound S hp) (signsRootpmppmppm_sound S hp) (recordsRootpmppmppm_sound S hp)
  decide +kernel

def midRootpmppmppm : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((165529/1000000),(599663/1000000)),((154571/1000000),(542049/1000000)),((47067/125000),(171459/200000)),((508267/1000000),(430813/500000)),((3022/15625),(129663/200000)),((85999/250000),(181247/250000)),((792103/1000000),1),((21703/200000),(271639/500000)),((53073/500000),(227731/500000)),((420209/500000),1)]

def boxRootpmppmppm : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((181589/1000000),(118749/200000)),((160551/1000000),(98517/250000)),((207867/500000),(171459/200000)),((510951/1000000),(430813/500000)),((3022/15625),(62081/100000)),((178243/500000),(341557/500000)),((19803/25000),1),((108527/1000000),(476411/1000000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

def cutsRootpmppmppm : List Cut := [
   ⟨5,2,false,(379261/500000)⟩,
   ⟨16,11,false,(476411/1000000)⟩,
   ⟨14,8,false,(312937/500000)⟩,
   ⟨24,7,true,(510951/1000000)⟩,
   ⟨26,9,false,(176459/250000)⟩,
   ⟨36,4,true,(174113/1000000)⟩,
   ⟨34,5,true,(15777/100000)⟩,
   ⟨28,5,false,(527549/1000000)⟩,
   ⟨33,9,true,(178243/500000)⟩,
   ⟨52,5,false,(198921/500000)⟩,
   ⟨53,9,false,(341557/500000)⟩,
   ⟨54,6,true,(411113/1000000)⟩,
   ⟨13,1,false,(34277/40000)⟩,
   ⟨21,4,false,(596471/1000000)⟩,
   ⟨14,8,false,(62081/100000)⟩,
   ⟨36,4,true,(18081/100000)⟩,
   ⟨34,5,true,(160261/1000000)⟩,
   ⟨42,3,false,(34277/40000)⟩,
   ⟨52,5,false,(197233/500000)⟩,
   ⟨54,6,true,(83049/200000)⟩,
   ⟨32,11,true,(108527/1000000)⟩,
   ⟨25,0,false,(876129/1000000)⟩,
   ⟨25,13,true,(840431/1000000)⟩,
   ⟨21,4,false,(594029/1000000)⟩,
   ⟨36,4,true,(36303/200000)⟩,
   ⟨34,5,true,(160523/1000000)⟩,
   ⟨52,5,false,(78821/200000)⟩,
   ⟨54,6,true,(51961/125000)⟩,
   ⟨35,10,true,(19803/25000)⟩,
   ⟨21,4,false,(148443/250000)⟩,
   ⟨36,4,true,(181589/1000000)⟩,
   ⟨34,5,true,(160551/1000000)⟩,
   ⟨52,5,false,(98517/250000)⟩,
   ⟨54,6,true,(207867/500000)⟩,
   ⟨21,4,false,(118749/200000)⟩]

theorem midRootpmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmppm) : midRootpmppmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmppmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmppmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmppm) : boxRootpmppmppm.Holds x := by
  have hb := midRootpmppmppm_sound S hp
  have hf := factorsRootpmppmppm_sound S hp
  have b0 : Box.Holds [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((181589/1000000),(148443/250000)),((160551/1000000),(78821/200000)),((51961/125000),(171459/200000)),((510951/1000000),(430813/500000)),((3022/15625),(62081/100000)),((178243/500000),(341557/500000)),((19803/25000),1),((108527/1000000),(476411/1000000)),((53073/500000),(227731/500000)),((840431/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmppmppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((181589/1000000),(118749/200000)),((160551/1000000),(98517/250000)),((207867/500000),(171459/200000)),((510951/1000000),(430813/500000)),((3022/15625),(62081/100000)),((178243/500000),(341557/500000)),((19803/25000),1),((108527/1000000),(476411/1000000)),((53073/500000),(227731/500000)),((840431/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmppmppm.drop 32).take 3) (by decide +kernel)
  exact b1

def combinationRootpmppmppm : Combination := ⟨[.coordinate 10 false,.coordinate 13 false,.physical 44,.physical 42,.coordinate 0 true,.coordinate 2 true,.coordinate 4 true,.coordinate 11 false,.coordinate 5 true,.coordinate 12 false,.coordinate 7 true,.coordinate 8 true,.coordinate 11 true,.coordinate 0 false,.coordinate 6 false,.coordinate 12 true,.coordinate 1 false,.coordinate 5 false,.coordinate 7 false,.coordinate 1 true,.coordinate 6 true,.coordinate 9 false,.coordinate 2 false,.coordinate 9 true,.coordinate 3 false,.physical 43,.coordinate 10 true,.coordinate 8 false,.coordinate 4 false,.coordinate 13 true,.physical 32,.physical 35,.physical 16,.physical 23,.physical 25,.coordinate 3 true,.physical 4,.physical 21,.physical 17,.physical 19,.physical 10,.physical 7,.physical 20,.physical 3,.physical 37,.physical 24,.physical 26,.physical 8,.physical 41,.physical 36,.physical 34,.physical 18,.physical 6,.physical 31,.physical 9,.physical 22,.physical 29,.physical 27,.physical 15,.physical 33,.physical 30,.physical 38,.physical 40,.physical 11,.physical 39,.physical 58,.physical 0,.physical 47,.physical 59,.physical 60,.physical 61,.physical 48,.physical 62,.physical 63,.physical 57,.physical 64,.physical 49,.physical 50,.physical 65,.physical 66,.physical 1,.physical 67,.physical 68,.physical 51,.physical 2,.physical 69,.physical 54,.physical 70,.physical 55,.physical 56,.physical 12,.physical 45,.physical 46],
   [(11,[0,1]),
    (13,[2,3]),
    (6,[0,4,4]),
    (27,[0,4,5]),
    (4,[0,4,6]),
    (2,[4,6,7]),
    (3,[4,8,9]),
    (25,[4,9,10]),
    (67,[0,4,11]),
    (12,[4,12,13]),
    (11,[4,12,14]),
    (1,[0,4,12]),
    (26,[4,9,12]),
    (10,[0,4,15]),
    (8,[3,4,13]),
    (1,[4,14,16]),
    (2,[0,4,17]),
    (11,[0,4,18]),
    (9,[0,0,4]),
    (35,[0,1,4]),
    (45,[2,4,9]),
    (1,[3,4,9]),
    (2,[7,8,19]),
    (55,[7,11,19]),
    (1,[7,15,19]),
    (2,[0,5,8]),
    (11,[0,5,20]),
    (19,[0,5,11]),
    (3,[0,5,12]),
    (9,[0,0,5]),
    (5,[2,6,20]),
    (20,[6,11,18]),
    (1,[6,9,12]),
    (1,[6,7,15]),
    (3,[0,1,6]),
    (6,[8,13,20]),
    (2,[8,9,12]),
    (2,[0,1,8]),
    (6,[13,20,21]),
    (29,[1,13,20]),
    (4,[0,1,20]),
    (5,[0,10,12]),
    (4,[0,10,15]),
    (10,[1,10,16]),
    (46,[7,11,15]),
    (6,[3,11,22]),
    (53,[0,1,11]),
    (8,[2,3,11]),
    (9,[9,12,23]),
    (2,[23,24,25]),
    (6,[14,23,25]),
    (9,[0,1,23]),
    (1,[2,3,26]),
    (1,[12,12,16]),
    (1,[12,12,27]),
    (8,[9,12,12]),
    (7,[9,12,15]),
    (2,[12,25,28]),
    (11,[9,12,18]),
    (1,[0,12,27]),
    (1,[0,12,21]),
    (4,[12,21,25]),
    (9,[0,9,12]),
    (8,[0,1,12]),
    (1,[0,12,25]),
    (6,[2,9,12]),
    (12,[12,25,25]),
    (19,[7,15,15]),
    (26,[0,1,15]),
    (1,[3,16,29]),
    (7,[3,21,29]),
    (1,[0,3,29]),
    (77,[2,3,29]),
    (10,[1,13,16]),
    (19,[1,13,24]),
    (7,[3,13,21]),
    (1,[0,3,13]),
    (11,[2,3,13]),
    (1,[1,16,28]),
    (1,[1,16,27]),
    (11,[1,16,21]),
    (1,[2,3,16]),
    (16,[0,9,22]),
    (5,[1,24,27]),
    (7,[14,17,25]),
    (1,[3,9,17]),
    (1,[17,25,25]),
    (20,[1,14,27]),
    (2,[1,7,14]),
    (9,[0,1,18]),
    (1,[0,0,21]),
    (7,[0,9,21]),
    (1,[3,9,21]),
    (9,[0,0,1]),
    (3,[2,2,9]),
    (4,[2,3,9]),
    (11,[25,30]),
    (4,[13,31]),
    (19,[22,31]),
    (12,[14,31]),
    (1,[18,31]),
    (7,[0,31]),
    (1,[19,32]),
    (3,[6,32]),
    (2,[8,32]),
    (31,[10,32]),
    (20,[11,32]),
    (3,[12,32]),
    (26,[15,32]),
    (73,[20,33]),
    (1,[34,35]),
    (1,[15,34]),
    (38,[22,34]),
    (1,[14,34]),
    (7,[27,34]),
    (9,[21,34]),
    (3,[0,34]),
    (49,[2,34]),
    (3,[1,36]),
    (1,[14,37]),
    (11,[2,37]),
    (1,[15,38]),
    (1,[6,39]),
    (2,[22,39]),
    (7,[0,40]),
    (2,[1,41]),
    (57,[42]),
    (3,[8,42]),
    (55,[26,42]),
    (38,[29,42]),
    (8,[13,42]),
    (1,[24,42]),
    (12,[7,42]),
    (2,[1,43]),
    (18,[26,44]),
    (6,[12,44]),
    (14,[13,44]),
    (1,[22,44]),
    (35,[45]),
    (4,[11,45]),
    (39,[29,45]),
    (33,[28,45]),
    (1,[17,45]),
    (74,[9,45]),
    (55,[46]),
    (9,[4,46]),
    (53,[19,46]),
    (32,[20,46]),
    (1,[12,46]),
    (16,[29,46]),
    (1,[0,46]),
    (7,[9,46]),
    (5,[1,47]),
    (14,[48]),
    (20,[11,48]),
    (5,[12,48]),
    (59,[29,48]),
    (11,[13,48]),
    (34,[22,48]),
    (24,[49]),
    (15,[4,49]),
    (26,[5,49]),
    (19,[20,49]),
    (6,[26,49]),
    (14,[29,49]),
    (2,[25,49]),
    (18,[50]),
    (10,[4,50]),
    (2,[19,50]),
    (5,[5,50]),
    (27,[20,50]),
    (1,[10,50]),
    (8,[11,50]),
    (3,[26,50]),
    (10,[29,50]),
    (2,[9,50]),
    (100,[51]),
    (1,[4,51]),
    (12,[26,51]),
    (71,[29,51]),
    (1,[28,51]),
    (30,[7,51]),
    (13,[1,52]),
    (12,[11,53]),
    (3,[1,54]),
    (15,[0,55]),
    (5,[0,56]),
    (24,[22,57]),
    (6,[14,57]),
    (2,[2,57]),
    (1,[24,58]),
    (6,[14,58]),
    (4,[9,59]),
    (13,[25,59]),
    (20,[6,60]),
    (8,[0,60]),
    (2,[25,61]),
    (9,[12,62]),
    (1,[3,63]),
    (24,[64]),
    (14,[4,64]),
    (1,[5,64]),
    (1,[35,64]),
    (5,[26,64]),
    (14,[29,64]),
    (32,[1,65]),
    (2,[3,65]),
    (1,[1,66]),
    (10,[5,67]),
    (3,[8,67]),
    (4,[21,67]),
    (3,[1,68]),
    (1,[3,69]),
    (9,[1,70]),
    (3,[12,71]),
    (1,[25,71]),
    (21,[1,72]),
    (19,[1,73]),
    (1,[3,74]),
    (4,[3,75]),
    (7,[23,76]),
    (1,[12,76]),
    (1,[0,76]),
    (1,[25,76]),
    (27,[5,77]),
    (1,[35,77]),
    (3,[26,77]),
    (4,[21,77]),
    (3,[7,77]),
    (8,[1,78]),
    (1,[3,79]),
    (61,[1,80]),
    (7,[1,81]),
    (1,[3,82]),
    (12,[4,83]),
    (2,[20,83]),
    (10,[26,83]),
    (1,[9,83]),
    (30,[1,84]),
    (53,[1,85]),
    (14,[13,86]),
    (1,[3,87]),
    (17,[4,88]),
    (46,[4,89]),
    (2,[10,89]),
    (13,[11,89]),
    (1,[14,89]),
    (9,[0,89]),
    (3,[29,90]),
    (11,[1,91]),
    (1,[3,92])]⟩

theorem terminalRootpmppmppm_checked : combinationRootpmppmppm.check polynomialsRootpmppmppm boxRootpmppmppm = true := by decide +kernel

theorem caseRootpmppmppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmppmppm) : False :=
  Combination.false_of_check (boxRootpmppmppm_sound S hp) (factorsRootpmppmppm_sound S hp) terminalRootpmppmppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
