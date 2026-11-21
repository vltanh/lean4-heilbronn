module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppppm

/-! Exact signed and affine deductions for rootpppppmp. -/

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

def pathRootpppppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) true,Bracket.fact (3,5,7) false,Bracket.fact (4,6,7) true]

def inputRootpppppmp : Box := [((528203/1000000),(410413/500000)),((104617/250000),(632337/1000000)),((65389/125000),(410413/500000)),((46647/125000),(632337/1000000)),((113291/1000000),(405743/1000000)),((147073/1000000),(131673/250000)),((156321/500000),(199129/250000)),((37733/200000),(601883/1000000)),((9821/40000),(160869/200000)),((148127/500000),(86261/100000)),((459877/500000),1),((363811/1000000),(9588/15625)),((113291/1000000),(240923/1000000)),((431273/500000),1)]

theorem inputRootpppppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmp) : inputRootpppppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmp) (by decide +kernel) hp))) (boxRootpppppm_sound S (scope_sound (earlier := pathRootpppppm) (later := pathRootpppppmp) (by decide +kernel) hp))
  exact b₀

def traceRootpppppmp : List SignStep := [
   .box (0,4,6) false (67950890571/1000000000000),
   .box (0,5,9) true (2917351783/100000000000),
   .box (0,6,9) true (-124660648523/1000000000000),
   .box (0,7,9) true (-197700881/50000000000),
   .box (1,3,5) false (554637613/1000000000000),
   .box (1,3,6) false (19433765739/250000000000),
   .box (1,4,5) false (-54014222863/1000000000000),
   .box (1,5,8) true (32655577481/500000000000),
   .box (2,3,5) true (-23046064009/250000000000),
   .box (2,4,5) true (695620879/62500000000),
   .box (3,5,9) false (-99268306159/500000000000),
   .box (3,6,9) false (777566583/1000000000000),
   .box (4,5,8) true (-55896359007/250000000000),
   .box (4,6,8) true (25861128817/500000000000),
   .box (5,8,9) true (-62498888091/500000000000),
   .extreme 3 4 true ⟨(0,6,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(3,7,8),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,3,4,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,1,4,5,6⟩ (Bracket.fact (7,4,5) true),
   .plucker ⟨8,2,6,7,9⟩ (Bracket.fact (8,6,9) false)]

def tableRootpppppmp : List SFact := conclusions (initial ++ pathRootpppppmp) traceRootpppppmp

theorem signsRootpppppmp_checked :
    replaySigns inputRootpppppmp (initial ++ pathRootpppppmp) traceRootpppppmp = some tableRootpppppmp := by decide +kernel

theorem signsRootpppppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmp) : AllHold (SFact.Holds V) tableRootpppppmp :=
  S.stage_signs hp (inputRootpppppmp_sound S hp) signsRootpppppmp_checked

def seedsRootpppppmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.floor (0,2,9) true,(45118487441/125000000000)),
   (.floor (0,3,9) true,(332395068801/500000000000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,4) true,(47661393601/125000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.floor (2,3,4) true,(367663/1000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,8,9) true [6,7],(347/500)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,5,8) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,8,9) false [],(93/1000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,3) false .box,(410413/500000)),
   (.cap (0,1,4) false .box,(259519325181/500000000000)),
   (.cap (0,3,4) true .box,(12574799317/15625000000)),
   (.cap (0,3,9) true .box,(117592014801/125000000000)),
   (.cap (1,2,3) true .box,(410413/500000)),
   (.cap (1,3,9) true .box,(473023538993/1000000000000)),
   (.cap (2,3,9) true .box,(416014608101/500000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,4,9) true .box,(259523/500000)),
   (.cap (2,8,9) true .box,(750779661/976562500)),
   (.cap (3,4,6) true .box,(67179023529/125000000000)),
   (.cap (3,5,9) false .box,(756298047243/1000000000000)),
   (.cap (5,8,9) true .box,(756298047243/1000000000000))]

def ancestorsRootpppppmp : Array Endpoint := #[
   ]

theorem seedsRootpppppmp_checked :
    (seedsRootpppppmp.all (fun (b,v) => b.check inputRootpppppmp tableRootpppppmp ancestorsRootpppppmp v)) = true := by decide +kernel

def stepsRootpppppmp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [7,2,9,0,32],⟨129,true,(118309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [11,8,12,7,35],⟨245,true,(171257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,28,17,19,38],⟨389,true,(60059/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,3,4⟩)) [20,2,9,5,36],⟨49,true,(148987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,9,20,44,36],⟨249,true,(79853/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,9,20,44,39],⟨139,true,(29109/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [48,46,17,20,37],⟨489,true,(25157/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 3 4 6 7)) [27,12,24,45,18,15,41],⟨257,true,(94007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [20,6,47,24,5,27,33],⟨679,true,(20957/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [38,17,50],⟨249,true,(185303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [30,29,52],⟨689,true,(58157/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,50,17,19,38],⟨389,true,(60641/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [14,2,49,4,34],⟨129,true,(124451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,9,20,56,39],⟨139,true,(29329/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [53,55,17,20,37],⟨489,true,(52291/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [38,17,58],⟨249,true,(189257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,58,17,19,38],⟨389,true,(24377/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [14,2,57,4,34],⟨129,true,(124873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,9,20,61,39],⟨139,true,(146721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [59,60,17,20,37],⟨489,true,(6581/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [38,17,63],⟨249,true,(189971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,63,17,19,38],⟨389,true,(60997/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [14,2,62,4,34],⟨129,true,(62451/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,9,20,66,39],⟨139,true,(73363/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [64,65,17,20,37],⟨489,true,(4217/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [67,3,5,8,2,12,31],⟨259,true,(30889/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 3 9)) [14,10,67,15,66,21,35],⟨569,true,(54703/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [38,17,68],⟨249,true,(1901/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,68,17,19,38],⟨389,true,(61007/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [14,2,67,4,34],⟨129,true,(15613/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,9,20,73,39],⟨139,true,(146727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [71,72,17,20,37],⟨489,true,(105449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 6 7)) [27,14,24,71,18,16,41],⟨279,true,(84541/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 5 7 8)) [22,17,26,69,23,76,37],⟨578,true,(110281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [38,17,75],⟨249,true,(47531/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,75,17,19,38],⟨389,true,(61009/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [78,79,17,20,37],⟨489,true,(105453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 6 7)) [27,14,24,78,18,16,41],⟨279,true,(84543/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 7 8 9)) [30,12,17,22,81,23,42],⟨278,true,(140439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [38,17,80],⟨249,true,(11883/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [83,79,17,20,37],⟨489,true,(52727/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 6 7)) [27,14,24,83,18,16,41],⟨279,true,(169087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,84,17,19,38],⟨389,true,(122019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [14,30,85,86,40],⟨379,true,(27697/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [12,30,22,17,51,86,43],⟨237,true,(67407/500000)⟩⟩]

def recordsRootpppppmp : Array Endpoint := recordsThrough seedsRootpppppmp stepsRootpppppmp 45

theorem recordsRootpppppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmp) : RecordsHold A recordsRootpppppmp := by
  have hsigns := signsRootpppppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppppmp_sound S hp) records_empty seedsRootpppppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppppmp stepsRootpppppmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppppmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppppmp stepsRootpppppmp 45) :=
    S.run_area hsigns h0 (ss := (stepsRootpppppmp.drop 24).take 21) (by decide +kernel)
  exact h1

def factorsRootpppppmp : List PhysicalFactor := [
   ⟨.endpoint (2,3,8) false 13,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) true 85,[((-169087/1000000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 17,[((-347/500),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,6,9) true 16,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,8) true 26,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,9) false 87,[((-27697/250000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 25,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,7) true 27,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,5) false 8,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 9,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (7,8,9) true 30,[((-93/1000),[]),(1,[8,11]),((-1),[8,13]),((-1),[9,10]),(1,[9,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (6,8,9) true 54,[((-58157/200000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (2,8,4,5) [6,7] false) true,[((-93/125),[]),((-1),[1,5]),(1,[1,11]),(1,[3,5]),((-1),[3,11]),((-1),[4]),(1,[10])]⟩,
   ⟨.relation (.quad (2,8,7,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,9]),(1,[5,8]),((-1),[8,11]),(1,[9,10])]⟩]

def polynomialsRootpppppmp : List Polynomial := factorsRootpppppmp.map PhysicalFactor.polynomial

theorem factorsRootpppppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmp) : ∀ p ∈ polynomialsRootpppppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppppmp_sound S hp) (signsRootpppppmp_sound S hp) (recordsRootpppppmp_sound S hp)
  decide +kernel

def midRootpppppmp : Box := [((528203/1000000),(410413/500000)),((104617/250000),(632337/1000000)),((65389/125000),(410413/500000)),((46647/125000),(632337/1000000)),((113291/1000000),(405743/1000000)),((147073/1000000),(131673/250000)),((156321/500000),(199129/250000)),((37733/200000),(601883/1000000)),((9821/40000),(160869/200000)),((148127/500000),(86261/100000)),((459877/500000),1),((363811/1000000),(9588/15625)),((113291/1000000),(240923/1000000)),((431273/500000),1)]

def boxRootpppppmp : Box := [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((46647/125000),(305097/500000)),((114467/1000000),(365327/1000000)),((76203/500000),(507593/1000000)),((40339/125000),(197451/250000)),((37733/200000),(18149/31250)),((214641/500000),(197451/250000)),((103203/250000),(195119/250000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

def cutsRootpppppmp : List Cut := [
   ⟨0,2,true,(523733/1000000)⟩,
   ⟨2,1,false,(306031/500000)⟩,
   ⟨2,10,true,(925201/1000000)⟩,
   ⟨2,11,true,(368533/1000000)⟩,
   ⟨2,12,false,(117593/500000)⟩,
   ⟨2,13,true,(871377/1000000)⟩,
   ⟨10,5,true,(30389/200000)⟩,
   ⟨8,4,false,(192731/500000)⟩,
   ⟨8,5,false,(129237/250000)⟩,
   ⟨6,6,false,(397191/500000)⟩,
   ⟨4,8,false,(200323/250000)⟩,
   ⟨3,6,true,(314401/1000000)⟩,
   ⟨1,8,true,(310407/1000000)⟩,
   ⟨13,9,false,(420201/500000)⟩,
   ⟨5,9,false,(418761/500000)⟩,
   ⟨14,7,false,(584433/1000000)⟩,
   ⟨15,3,false,(306031/500000)⟩,
   ⟨17,4,false,(366291/1000000)⟩,
   ⟨18,9,true,(174651/500000)⟩,
   ⟨0,2,true,(105691/200000)⟩,
   ⟨9,0,false,(406771/500000)⟩,
   ⟨12,4,true,(57157/500000)⟩,
   ⟨8,5,false,(509653/1000000)⟩,
   ⟨4,8,false,(797143/1000000)⟩,
   ⟨3,6,true,(320513/1000000)⟩,
   ⟨1,8,true,(319193/1000000)⟩,
   ⟨13,9,false,(208991/250000)⟩,
   ⟨7,8,true,(189671/500000)⟩,
   ⟨5,9,false,(821373/1000000)⟩,
   ⟨14,7,false,(58177/100000)⟩,
   ⟨16,0,true,(105691/200000)⟩,
   ⟨16,2,false,(406771/500000)⟩,
   ⟨18,9,true,(9641/25000)⟩,
   ⟨11,12,true,(57157/500000)⟩,
   ⟨2,1,false,(610437/1000000)⟩,
   ⟨2,10,true,(925829/1000000)⟩,
   ⟨2,11,true,(369773/1000000)⟩,
   ⟨2,13,true,(109057/125000)⟩,
   ⟨9,0,false,(813159/1000000)⟩,
   ⟨10,5,true,(152349/1000000)⟩,
   ⟨12,4,true,(1787/15625)⟩,
   ⟨8,5,false,(508461/1000000)⟩,
   ⟨6,6,false,(24701/31250)⟩,
   ⟨4,8,false,(791741/1000000)⟩,
   ⟨3,6,true,(40281/125000)⟩,
   ⟨13,9,false,(402789/500000)⟩,
   ⟨7,8,true,(6386/15625)⟩,
   ⟨14,7,false,(36311/62500)⟩,
   ⟨16,2,false,(813159/1000000)⟩,
   ⟨15,3,false,(610437/1000000)⟩,
   ⟨17,4,false,(73089/200000)⟩,
   ⟨18,9,true,(401909/1000000)⟩,
   ⟨11,12,true,(1787/15625)⟩,
   ⟨0,2,true,(105939/200000)⟩,
   ⟨2,1,false,(38147/62500)⟩,
   ⟨2,10,true,(462931/500000)⟩,
   ⟨2,11,true,(184919/500000)⟩,
   ⟨2,13,true,(872513/1000000)⟩,
   ⟨9,0,false,(812527/1000000)⟩,
   ⟨10,5,true,(152371/1000000)⟩,
   ⟨12,4,true,(114457/1000000)⟩,
   ⟨8,5,false,(253893/500000)⟩,
   ⟨6,6,false,(39511/50000)⟩,
   ⟨4,8,false,(39511/50000)⟩,
   ⟨3,6,true,(322567/1000000)⟩,
   ⟨13,9,false,(158149/200000)⟩,
   ⟨7,8,true,(105373/250000)⟩,
   ⟨14,7,false,(116167/200000)⟩,
   ⟨16,0,true,(105939/200000)⟩,
   ⟨16,2,false,(812527/1000000)⟩,
   ⟨15,3,false,(38147/62500)⟩,
   ⟨17,4,false,(365401/1000000)⟩,
   ⟨18,9,true,(20433/50000)⟩,
   ⟨11,12,true,(114457/1000000)⟩,
   ⟨0,2,true,(3311/6250)⟩,
   ⟨2,1,false,(61021/100000)⟩,
   ⟨2,10,true,(925917/1000000)⟩,
   ⟨2,11,true,(369947/1000000)⟩,
   ⟨2,13,true,(872607/1000000)⟩,
   ⟨9,0,false,(812461/1000000)⟩,
   ⟨10,5,true,(76203/500000)⟩,
   ⟨12,4,true,(114467/1000000)⟩,
   ⟨8,5,false,(7932/15625)⟩,
   ⟨6,6,false,(789869/1000000)⟩,
   ⟨4,8,false,(789869/1000000)⟩,
   ⟨3,6,true,(64537/200000)⟩,
   ⟨13,9,false,(196071/250000)⟩,
   ⟨7,8,true,(426393/1000000)⟩,
   ⟨14,7,false,(29039/50000)⟩,
   ⟨16,0,true,(3311/6250)⟩,
   ⟨16,2,false,(812461/1000000)⟩,
   ⟨15,3,false,(61021/100000)⟩,
   ⟨17,4,false,(365327/1000000)⟩,
   ⟨18,9,true,(205649/500000)⟩,
   ⟨11,12,true,(114467/1000000)⟩,
   ⟨0,2,true,(529869/1000000)⟩,
   ⟨2,1,false,(305097/500000)⟩,
   ⟨2,11,true,(369959/1000000)⟩,
   ⟨2,13,true,(872617/1000000)⟩,
   ⟨9,0,false,(812403/1000000)⟩,
   ⟨8,5,false,(507593/1000000)⟩,
   ⟨6,6,false,(98729/125000)⟩,
   ⟨4,8,false,(98729/125000)⟩,
   ⟨3,6,true,(40339/125000)⟩,
   ⟨13,9,false,(781809/1000000)⟩,
   ⟨7,8,true,(428323/1000000)⟩,
   ⟨14,7,false,(18149/31250)⟩,
   ⟨16,0,true,(529869/1000000)⟩,
   ⟨16,2,false,(812403/1000000)⟩,
   ⟨15,3,false,(305097/500000)⟩,
   ⟨18,9,true,(51539/125000)⟩,
   ⟨0,2,true,(529881/1000000)⟩,
   ⟨6,6,false,(197451/250000)⟩,
   ⟨4,8,false,(197451/250000)⟩,
   ⟨13,9,false,(390417/500000)⟩,
   ⟨7,8,true,(42903/100000)⟩,
   ⟨16,0,true,(529881/1000000)⟩,
   ⟨18,9,true,(10317/25000)⟩,
   ⟨13,9,false,(195119/250000)⟩,
   ⟨7,8,true,(214641/500000)⟩,
   ⟨18,9,true,(103203/250000)⟩]

theorem midRootpppppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmp) : midRootpppppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmp) : boxRootpppppmp.Holds x := by
  have hb := midRootpppppmp_sound S hp
  have hf := factorsRootpppppmp_sound S hp
  have b0 : Box.Holds [((105691/200000),(406771/500000)),((104617/250000),(306031/500000)),((105691/200000),(406771/500000)),((46647/125000),(306031/500000)),((57157/500000),(366291/1000000)),((30389/200000),(509653/1000000)),((320513/1000000),(397191/500000)),((37733/200000),(58177/100000)),((189671/500000),(797143/1000000)),((174651/500000),(821373/1000000)),((925201/1000000),1),((368533/1000000),(9588/15625)),((113291/1000000),(117593/500000)),((871377/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppppmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((105691/200000),(812527/1000000)),((104617/250000),(38147/62500)),((105939/200000),(813159/1000000)),((46647/125000),(610437/1000000)),((114457/1000000),(73089/200000)),((152371/1000000),(253893/500000)),((40281/125000),(39511/50000)),((37733/200000),(36311/62500)),((6386/15625),(39511/50000)),((401909/1000000),(402789/500000)),((462931/500000),1),((184919/500000),(9588/15625)),((1787/15625),(117593/500000)),((872513/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppppmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((3311/6250),(812461/1000000)),((104617/250000),(61021/100000)),((529869/1000000),(812461/1000000)),((46647/125000),(61021/100000)),((114467/1000000),(365327/1000000)),((76203/500000),(7932/15625)),((64537/200000),(789869/1000000)),((37733/200000),(29039/50000)),((426393/1000000),(789869/1000000)),((205649/500000),(196071/250000)),((925917/1000000),1),((369947/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872607/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpppppmp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((46647/125000),(305097/500000)),((114467/1000000),(365327/1000000)),((76203/500000),(507593/1000000)),((40339/125000),(197451/250000)),((37733/200000),(18149/31250)),((214641/500000),(197451/250000)),((103203/250000),(195119/250000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpppppmp.drop 96).take 25) (by decide +kernel)
  exact b3

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
