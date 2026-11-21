module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmpmppp

/-! Exact signed and affine deductions for rootpmpmpppm. -/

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

def pathRootpmpmpppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,5) false]

def inputRootpmpmpppm : Box := [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((160019/1000000),(297279/500000)),((154709/1000000),(31563/62500)),((393777/1000000),(94789/125000)),((553163/1000000),(430813/500000)),((3022/15625),(639409/1000000)),((179821/500000),(750083/1000000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(227731/500000)),((420719/500000),1)]

theorem inputRootpmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppm) : inputRootpmpmpppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmpmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmpppm) (by decide +kernel) hp))) (boxRootpmpmppp_sound S (scope_sound (earlier := pathRootpmpmppp) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  exact b₀

def traceRootpmpmpppm : List SignStep := [
   .box (0,3,6) true (4961033/1250000000),
   .box (0,5,8) false (1166673559/100000000000),
   .box (0,6,8) false (-17754825467/62500000000),
   .box (0,6,9) true (30549484943/500000000000),
   .box (0,7,8) false (-29963973403/200000000000),
   .box (1,3,5) false (-706464611/125000000000),
   .box (1,4,5) false (-10897897051/62500000000),
   .box (1,5,6) true (45691961499/1000000000000),
   .box (1,6,8) false (4450006407/62500000000),
   .box (2,3,5) true (-78651406933/1000000000000),
   .box (2,4,5) true (-13793/200000),
   .box (2,4,7) true (-12057/500000),
   .box (3,5,9) false (-19528495487/250000000000),
   .box (4,5,8) true (-139957283251/1000000000000),
   .box (4,6,8) true (59995318011/1000000000000),
   .box (4,7,8) true (-62507840559/1000000000000),
   .box (5,6,8) false (541090271/8000000000),
   .extreme 0 2 true ⟨(1,5,6),[],2,Bracket.fact (5,6,2) false⟩,
   .extreme 8 3 true ⟨(1,5,6),[],3,Bracket.fact (5,6,3) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (39909666181/62500000000) .box,
   .capacity ⟨(1,3,4),[6],7,Bracket.fact (1,3,7) false⟩ true (8883030837/15625000000) .box,
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (286167296367/500000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true),
   .capacity ⟨(0,1,6),[7],5,Bracket.fact (6,0,5) true⟩ false (82957152653/125000000000) .box]

def tableRootpmpmpppm : List SFact := conclusions (initial ++ pathRootpmpmpppm) traceRootpmpmpppm

theorem signsRootpmpmpppm_checked :
    replaySigns inputRootpmpmpppm (initial ++ pathRootpmpmpppm) traceRootpmpmpppm = some tableRootpmpmpppm := by decide +kernel

theorem signsRootpmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppm) : AllHold (SFact.Holds V) tableRootpmpmpppm :=
  S.stage_signs hp (inputRootpmpmpppm_sound S hp) signsRootpmpmpppm_checked

def seedsRootpmpmpppm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(230242481/500000000)),
   (.cost (0,1,3) false [5,7],(347/500)),
   (.floor (0,1,4) false,(230242481/500000000)),
   (.floor (0,1,8) false,(36440899/62500000)),
   (.floor (0,2,3) true,(63969588907/250000000000)),
   (.floor (0,2,4) true,(663523/1000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [5],(279/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.floor (0,4,8) false,(39832836769/62500000000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(6741969163/15625000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.ancestor ⟨128,true,(107167/1000000)⟩ 0,(107167/1000000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨138,true,(291871/1000000)⟩ 1,(291871/1000000)),
   (.ancestor ⟨147,true,(1961/15625)⟩ 2,(1961/15625)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 3,(124599/1000000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.floor (2,3,4) true,(9293/62500)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cap (0,1,2) false .box,(46565542639/62500000000)),
   (.cap (0,1,3) false .box,(875177/1000000)),
   (.cap (0,1,6) false .box,(82957152653/125000000000)),
   (.cap (0,2,3) true .box,(390911829/625000000)),
   (.cap (0,2,4) true .box,(53207/62500)),
   (.cap (0,3,4) true .box,(186030411093/250000000000)),
   (.cap (0,4,8) false .box,(927514756911/1000000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 4,(721/1000)),
   (.cap (1,2,4) true .box,(53207/62500)),
   (.cap (1,3,8) false .box,(80989276891/125000000000)),
   (.cap (1,4,8) false .box,(50238165699/62500000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 5,(153/500)),
   (.cap (2,4,8) false .box,(336477/1000000))]

def ancestorsRootpmpmpppm : Array Endpoint := #[
   recordAt recordsRootpmpmppp 110,
   recordAt recordsRootpmpmppp 121,
   recordAt recordsRootpmpmppp 58,
   recordAt recordsGlobalFinal 131,
   recordAt recordsRootpmpmppp 54,
   recordAt recordsRootpmpmppp 55]

theorem seedsRootpmpmpppm_checked :
    (seedsRootpmpmpppm.all (fun (b,v) => b.check inputRootpmpmpppm tableRootpmpmpppm ancestorsRootpmpmpppm v)) = true := by decide +kernel

theorem ancestorsRootpmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppm) : RecordsHold A ancestorsRootpmpmpppm := by
  intro i hi
  have h : i < 6 := hi
  interval_cases i
  · exact S.area_record (recordsRootpmpmppp_sound S (scope_sound (earlier := pathRootpmpmppp) (later := pathRootpmpmpppm) (by decide +kernel) hp)) 110
  · exact S.area_record (recordsRootpmpmppp_sound S (scope_sound (earlier := pathRootpmpmppp) (later := pathRootpmpmpppm) (by decide +kernel) hp)) 121
  · exact S.area_record (recordsRootpmpmppp_sound S (scope_sound (earlier := pathRootpmpmppp) (later := pathRootpmpmpppm) (by decide +kernel) hp)) 58
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmpppm) (by decide +kernel) hp)) 131
  · exact S.area_record (recordsRootpmpmppp_sound S (scope_sound (earlier := pathRootpmpmppp) (later := pathRootpmpmpppm) (by decide +kernel) hp)) 54
  · exact S.area_record (recordsRootpmpmppp_sound S (scope_sound (earlier := pathRootpmpmppp) (later := pathRootpmpmpppm) (by decide +kernel) hp)) 55

def stepsRootpmpmpppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [43,7,10],⟨345,false,(279061/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,5⟩)) [7,2,10,1,43],⟨15,true,(144287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [4,10,5,7,43],⟨25,true,(57453/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,8⟩)) [21,3,30,1,47],⟨17,true,(36661/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,8⟩)) [16,30,19,23,48],⟨127,true,(97027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,7,8⟩)) [20,30,21,24,47],⟨147,true,(69831/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,8⟩)) [31,6,32,5,41],⟨248,true,(1887/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,4⟩)) [57,3,24,6,44],⟨128,true,(145503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,4,6⟩)) [37,3,29,11,48],⟨68,true,(9021/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,2,3,4⟩)) [32,11,35,6,50],⟨38,true,(201857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 5 6 8)) [25,60,29,7,27,8,39],⟨568,true,(133719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 4 8)) [35,53,57,7,32,10,49],⟨58,true,(99891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,59,30,8,22,14,40],⟨378,true,(120449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [7,18,12,15,8,17,38],⟨356,true,(123511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,55,13,15,9,17,38],⟨357,true,(100797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,30,57,54,6,56,44],⟨127,true,(104401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,36,15,14,4,28,39],⟨267,true,(4879/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [22,14,60,28,3,36,39],⟨678,true,(114423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [28,54,14],⟨16,true,(73861/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [42,53,10],⟨245,false,(321703/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [64,7,12],⟨36,true,(309511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [65,7,13],⟨37,true,(286797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,8))) [62,12,61],⟨68,true,(32661/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [67,66,28],⟨126,true,(19961/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [63,21,30],⟨138,true,(306449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,68],⟨168,true,(300423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,8⟩)) [16,30,58,56,48],⟨127,true,(13197/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,73,30,71,75,14,40],⟨378,true,(33021/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [7,74,12,15,71,17,38],⟨356,true,(3309/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,77,13,15,72,17,38],⟨357,true,(102837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [69,57,76,5,3,33,46],⟨68,true,(175119/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [75,14,60,28,3,36,39],⟨678,true,(28993/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [79,7,12],⟨36,true,(7959/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [80,7,13],⟨37,true,(288837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [67,77,28],⟨126,true,(320551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [78,21,30],⟨138,true,(79521/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,82],⟨168,true,(75493/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,1,86,4,45],⟨38,true,(202403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,81,30,83,86,14,40],⟨378,true,(69133/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [7,85,12,15,83,17,38],⟨356,true,(133611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,77,13,15,84,17,38],⟨357,true,(25773/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [69,57,87,5,3,33,46],⟨68,true,(70289/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [86,14,88,28,3,36,39],⟨678,true,(58633/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [90,7,12],⟨36,true,(319611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [91,7,13],⟨37,true,(72273/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [89,21,30],⟨138,true,(162133/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,93],⟨168,true,(151633/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,1,96,4,45],⟨38,true,(204597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,92,30,94,96,14,40],⟨378,true,(139477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [7,85,12,15,94,17,38],⟨356,true,(133767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,77,13,15,95,17,38],⟨357,true,(103123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [69,57,97,5,3,33,46],⟨68,true,(352453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [96,14,98,28,3,36,39],⟨678,true,(118157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [100,7,12],⟨36,true,(319767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [101,7,13],⟨37,true,(289123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [99,21,30],⟨138,true,(325477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,103],⟨168,true,(304157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,1,106,4,45],⟨38,true,(205027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,102,30,104,106,14,40],⟨378,true,(139809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [7,85,12,15,104,17,38],⟨356,true,(66893/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,77,13,15,105,17,38],⟨357,true,(103127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [69,57,107,5,3,33,46],⟨68,true,(88287/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [106,14,108,28,3,36,39],⟨678,true,(118331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [110,7,12],⟨36,true,(159893/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [111,7,13],⟨37,true,(289127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [109,21,30],⟨138,true,(325809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,113],⟨168,true,(304331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,1,116,4,45],⟨38,true,(25643/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 6)) [17,114,25,4,85,7,39],⟨256,true,(149617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,112,30,114,116,14,40],⟨378,true,(34989/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [7,85,12,15,114,17,38],⟨356,true,(133789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,77,13,15,115,17,38],⟨357,true,(12891/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [69,57,117,5,3,33,46],⟨68,true,(353283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [116,14,118,28,3,36,39],⟨678,true,(118379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [121,7,12],⟨36,true,(319789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [122,21,26],⟨135,true,(36141/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [120,21,30],⟨138,true,(81489/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,124],⟨168,true,(304379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,1,127,4,45],⟨38,true,(205197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,123,30,125,127,14,40],⟨378,true,(34999/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [69,57,128,5,3,33,46],⟨68,true,(353321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [127,14,129,28,3,36,39],⟨678,true,(74/625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [130,21,30],⟨138,true,(81499/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,132],⟨168,true,(761/2500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,1,133,4,45],⟨38,true,(205211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,131,30,125,133,14,40],⟨378,true,(140007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [69,57,134,5,3,33,46],⟨68,true,(353337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [133,14,135,28,3,36,39],⟨678,true,(59203/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [136,21,30],⟨138,true,(326007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,138],⟨168,true,(152203/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,137,30,125,139,14,40],⟨378,true,(140011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [69,57,140,5,3,33,46],⟨68,true,(176671/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [141,21,30],⟨138,true,(326011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [32,1,143,4,45],⟨38,true,(6413/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 7 8)) [21,142,30,125,143,14,40],⟨378,true,(35003/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [143,14,144,28,3,36,39],⟨678,true,(14801/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [145,21,30],⟨138,true,(81503/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [30,28,146],⟨168,true,(38051/125000)⟩⟩]

def recordsRootpmpmpppm : Array Endpoint := recordsThrough seedsRootpmpmpppm stepsRootpmpmpppm 98

theorem recordsRootpmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppm) : RecordsHold A recordsRootpmpmpppm := by
  have hsigns := signsRootpmpmpppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmpppm_sound S hp) (ancestorsRootpmpmpppm_sound S hp) seedsRootpmpmpppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpmpppm stepsRootpmpmpppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmpmpppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmpmpppm stepsRootpmpmpppm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmpmpppm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmpmpppm stepsRootpmpmpppm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmpmpppm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmpmpppm stepsRootpmpmpppm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmpmpppm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmpmpppm stepsRootpmpmpppm 98) :=
    S.run_area hsigns h3 (ss := (stepsRootpmpmpppm.drop 96).take 2) (by decide +kernel)
  exact h4

def factorsRootpmpmpppm : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) false 34,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (1,2,5) false 17,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,7,8) false 30,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,5,6) true 25,[((-279/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 28,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,3,5) true 7,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,4,5) false 10,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,1,7) false 54,[((-36661/200000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 52,[((-144287/1000000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 69,[((-73861/200000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 13,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩]

def polynomialsRootpmpmpppm : List Polynomial := factorsRootpmpmpppm.map PhysicalFactor.polynomial

theorem factorsRootpmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppm) : ∀ p ∈ polynomialsRootpmpmpppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmpmpppm_sound S hp) (signsRootpmpmpppm_sound S hp) (recordsRootpmpmpppm_sound S hp)
  decide +kernel

def midRootpmpmpppm : Box := [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((160019/1000000),(297279/500000)),((154709/1000000),(31563/62500)),((393777/1000000),(94789/125000)),((553163/1000000),(430813/500000)),((3022/15625),(639409/1000000)),((179821/500000),(750083/1000000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(227731/500000)),((420719/500000),1)]

def boxRootpmpmpppm : Box := [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((103947/500000),(576599/1000000)),((173171/1000000),(503541/1000000)),((223307/500000),(94789/125000)),((553163/1000000),(430813/500000)),((209449/1000000),(24281/40000)),((382183/1000000),(374397/500000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(227731/500000)),((420719/500000),1)]

def cutsRootpmpmpppm : List Cut := [
   ⟨8,4,true,(82433/500000)⟩,
   ⟨9,6,true,(421977/1000000)⟩,
   ⟨7,8,true,(209449/1000000)⟩,
   ⟨0,8,false,(153987/250000)⟩,
   ⟨2,9,true,(18799/50000)⟩,
   ⟨10,4,true,(83593/500000)⟩,
   ⟨5,5,true,(4921/31250)⟩,
   ⟨6,4,true,(98743/500000)⟩,
   ⟨3,5,false,(251863/500000)⟩,
   ⟨4,9,false,(374397/500000)⟩,
   ⟨11,6,true,(434321/1000000)⟩,
   ⟨1,4,false,(59187/100000)⟩,
   ⟨0,8,false,(609481/1000000)⟩,
   ⟨2,9,true,(380481/1000000)⟩,
   ⟨5,5,true,(169157/1000000)⟩,
   ⟨6,4,true,(205239/1000000)⟩,
   ⟨3,5,false,(503587/1000000)⟩,
   ⟨11,6,true,(442441/1000000)⟩,
   ⟨1,4,false,(72563/125000)⟩,
   ⟨0,8,false,(607699/1000000)⟩,
   ⟨2,9,true,(381721/1000000)⟩,
   ⟨5,5,true,(172147/1000000)⟩,
   ⟨6,4,true,(207223/1000000)⟩,
   ⟨3,5,false,(7868/15625)⟩,
   ⟨11,6,true,(27863/62500)⟩,
   ⟨1,4,false,(144399/250000)⟩,
   ⟨0,8,false,(75901/125000)⟩,
   ⟨2,9,true,(382063/1000000)⟩,
   ⟨5,5,true,(10807/62500)⟩,
   ⟨6,4,true,(207731/1000000)⟩,
   ⟨11,6,true,(223209/500000)⟩,
   ⟨1,4,false,(576851/1000000)⟩,
   ⟨0,8,false,(607073/1000000)⟩,
   ⟨2,9,true,(382157/1000000)⟩,
   ⟨5,5,true,(43277/250000)⟩,
   ⟨6,4,true,(207861/1000000)⟩,
   ⟨3,5,false,(503541/1000000)⟩,
   ⟨11,6,true,(223287/500000)⟩,
   ⟨1,4,false,(576661/1000000)⟩,
   ⟨0,8,false,(151759/250000)⟩,
   ⟨2,9,true,(382183/1000000)⟩,
   ⟨5,5,true,(86579/500000)⟩,
   ⟨6,4,true,(103947/500000)⟩,
   ⟨11,6,true,(223307/500000)⟩,
   ⟨1,4,false,(144153/250000)⟩,
   ⟨0,8,false,(24281/40000)⟩,
   ⟨5,5,true,(173171/1000000)⟩,
   ⟨1,4,false,(576599/1000000)⟩]

theorem midRootpmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppm) : midRootpmpmpppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmpmpppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmpmpppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppm) : boxRootpmpmpppm.Holds x := by
  have hb := midRootpmpmpppm_sound S hp
  have hf := factorsRootpmpmpppm_sound S hp
  have b0 : Box.Holds [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((207731/1000000),(576851/1000000)),((10807/62500),(7868/15625)),((223209/500000),(94789/125000)),((553163/1000000),(430813/500000)),((209449/1000000),(75901/125000)),((382063/1000000),(374397/500000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(227731/500000)),((420719/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmpmpppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((103947/500000),(576599/1000000)),((173171/1000000),(503541/1000000)),((223307/500000),(94789/125000)),((553163/1000000),(430813/500000)),((209449/1000000),(24281/40000)),((382183/1000000),(374397/500000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(227731/500000)),((420719/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmpmpppm.drop 32).take 16) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
