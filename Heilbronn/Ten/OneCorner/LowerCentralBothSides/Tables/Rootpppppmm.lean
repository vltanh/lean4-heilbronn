module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppppm

/-! Exact signed and affine deductions for rootpppppmm. -/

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

def pathRootpppppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) true,Bracket.fact (3,5,7) false,Bracket.fact (4,6,7) false]

def inputRootpppppmm : Box := [((528203/1000000),(410413/500000)),((104617/250000),(632337/1000000)),((65389/125000),(410413/500000)),((46647/125000),(632337/1000000)),((113291/1000000),(405743/1000000)),((147073/1000000),(131673/250000)),((156321/500000),(199129/250000)),((37733/200000),(601883/1000000)),((9821/40000),(160869/200000)),((148127/500000),(86261/100000)),((459877/500000),1),((363811/1000000),(9588/15625)),((113291/1000000),(240923/1000000)),((431273/500000),1)]

theorem inputRootpppppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmm) : inputRootpppppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmm) (by decide +kernel) hp))) (boxRootpppppm_sound S (scope_sound (earlier := pathRootpppppm) (later := pathRootpppppmm) (by decide +kernel) hp))
  exact b₀

def traceRootpppppmm : List SignStep := [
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
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨8,2,6,7,9⟩ (Bracket.fact (8,6,9) false)]

def tableRootpppppmm : List SFact := conclusions (initial ++ pathRootpppppmm) traceRootpppppmm

theorem signsRootpppppmm_checked :
    replaySigns inputRootpppppmm (initial ++ pathRootpppppmm) traceRootpppppmm = some tableRootpppppmm := by decide +kernel

theorem signsRootpppppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmm) : AllHold (SFact.Holds V) tableRootpppppmm :=
  S.stage_signs hp (inputRootpppppmm_sound S hp) signsRootpppppmm_checked

def seedsRootpppppmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.floor (0,2,9) true,(45118487441/125000000000)),
   (.floor (1,2,4) true,(47661393601/125000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.floor (2,3,4) true,(367663/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,8,9) true [6,7],(347/500)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) true [7],(279/1000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,4) false .box,(259519325181/500000000000)),
   (.cap (0,3,9) true .box,(117592014801/125000000000)),
   (.cap (1,3,9) true .box,(473023538993/1000000000000)),
   (.cap (2,3,9) true .box,(416014608101/500000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,4,9) true .box,(259523/500000)),
   (.cap (2,8,9) true .box,(750779661/976562500)),
   (.cap (4,6,9) false .box,(110921811669/250000000000))]

def ancestorsRootpppppmm : Array Endpoint := #[
   ]

theorem seedsRootpppppmm_checked :
    (seedsRootpppppmm.all (fun (b,v) => b.check inputRootpppppmm tableRootpppppmm ancestorsRootpppppmm v)) = true := by decide +kernel

def stepsRootpppppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [36,15,16],⟨689,false,(582799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [7,2,10,0,30],⟨129,true,(118309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,26,17,18,34],⟨389,true,(60059/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,10,19,39,32],⟨249,true,(79853/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,10,19,39,35],⟨139,true,(29109/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [41,40,17,19,33],⟨489,true,(25157/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,6,7,8⟩)) [17,27,16,29,38],⟨279,true,(25117/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 4 6 7 9)) [23,6,27,3,25,5,37],⟨27,true,(11429/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [28,11,43,12,24,13,33],⟨468,true,(165719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 2 6 8 9)) [15,19,28,11,16,18,36],⟨346,true,(77963/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [34,17,43],⟨249,true,(185303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,28,46,27,37],⟨678,true,(2913/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,43,17,18,34],⟨389,true,(60641/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [14,2,42,6,31],⟨129,true,(124451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,10,19,51,35],⟨139,true,(29329/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [48,50,17,19,33],⟨489,true,(52291/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [14,29,44,50,36],⟨379,true,(103763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [28,11,53,12,24,13,33],⟨468,true,(166161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [34,17,53],⟨249,true,(189257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [54,20,27],⟨369,true,(289763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,49,27],⟨689,true,(17451/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [47,27,57,23,37],⟨367,true,(93419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,58,55,27,37],⟨678,true,(46677/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,53,17,18,34],⟨389,true,(24377/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [14,2,52,6,31],⟨129,true,(124873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [14,10,19,62,35],⟨139,true,(146721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [56,61,17,19,33],⟨489,true,(6581/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [14,29,44,61,36],⟨379,true,(103861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [58,11,64,12,24,13,33],⟨468,true,(2599/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 2 6 8 9)) [15,19,58,11,16,18,36],⟨346,true,(156029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [34,17,64],⟨249,true,(189971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [65,59,27],⟨369,true,(7257/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,60,27],⟨689,true,(139677/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [67,27,69,23,37],⟨367,true,(93549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,70,66,27,37],⟨678,true,(93419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,64,17,18,34],⟨389,true,(60997/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [14,2,63,6,31],⟨129,true,(62451/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [68,73,17,19,33],⟨489,true,(4217/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [14,29,44,73,36],⟨379,true,(103879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 4 6 7 9)) [23,74,27,7,25,9,37],⟨127,true,(25119/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [70,11,75,12,24,13,33],⟨468,true,(41603/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 2 6 8 9)) [15,19,70,11,16,18,36],⟨346,true,(31219/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [34,17,75],⟨249,true,(1901/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [76,71,27],⟨369,true,(72607/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,72,27],⟨689,true,(279419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [79,27,81,23,37],⟨367,true,(46797/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,82,78,27,37],⟨678,true,(93449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,75,17,18,34],⟨389,true,(61007/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [80,85,17,19,33],⟨489,true,(105449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [14,29,44,85,36],⟨379,true,(103883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [82,11,86,12,24,13,33],⟨468,true,(166443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 2 6 8 9)) [15,19,82,11,16,18,36],⟨346,true,(78063/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [34,17,86],⟨249,true,(47531/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [87,83,27],⟨369,true,(290477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,84,27],⟨689,true,(279449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [89,27,91,23,37],⟨367,true,(93611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,92,88,27,37],⟨678,true,(46731/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [13,86,17,18,34],⟨389,true,(61009/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [90,95,17,19,33],⟨489,true,(105453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [92,11,96,12,24,13,33],⟨468,true,(166457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 2 6 8 9)) [15,19,92,11,16,18,36],⟨346,true,(156141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [34,17,96],⟨249,true,(11883/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [87,93,27],⟨369,true,(145247/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,94,27],⟨689,true,(139731/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [98,27,100,23,37],⟨367,true,(93617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,101,97,27,37],⟨678,true,(93467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [99,95,17,19,33],⟨489,true,(52727/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [101,11,104,12,24,13,33],⟨468,true,(83231/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 2 6 8 9)) [15,19,101,11,16,18,36],⟨346,true,(156147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [87,102,27],⟨369,true,(581/2000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,103,27],⟨689,true,(279467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [106,27,107,23,37],⟨367,true,(4681/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,108,105,27,37],⟨678,true,(93469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [108,11,104,12,24,13,33],⟨468,true,(33293/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 2 6 8 9)) [15,19,108,11,16,18,36],⟨346,true,(156149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [87,109,27],⟨369,true,(290503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,110,27],⟨689,true,(279469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [112,27,113,23,37],⟨367,true,(93621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,114,111,27,37],⟨678,true,(9347/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [114,11,104,12,24,13,33],⟨468,true,(83233/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [87,115,27],⟨369,true,(36313/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,116,27],⟨689,true,(27947/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [23,119,117,27,37],⟨678,true,(93471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 2 6 8 9)) [15,19,119,11,16,18,36],⟨346,true,(156151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [29,120,27],⟨689,true,(279471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [121,27,118,23,37],⟨367,true,(46811/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [87,123,27],⟨369,true,(58101/200000)⟩⟩]

def recordsRootpppppmm : Array Endpoint := recordsThrough seedsRootpppppmm stepsRootpppppmm 87

theorem recordsRootpppppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmm) : RecordsHold A recordsRootpppppmm := by
  have hsigns := signsRootpppppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppppmm_sound S hp) records_empty seedsRootpppppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppppmm stepsRootpppppmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppppmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppppmm stepsRootpppppmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpppppmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpppppmm stepsRootpppppmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpppppmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpppppmm stepsRootpppppmm 87) :=
    S.run_area hsigns h2 (ss := (stepsRootpppppmm.drop 72).take 15) (by decide +kernel)
  exact h3

def factorsRootpppppmm : List PhysicalFactor := [
   ⟨.endpoint (2,3,8) false 13,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 12,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 44,[((-25117/200000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 17,[((-347/500),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,6,9) true 16,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,8) true 22,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,9) false 87,[((-103883/1000000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 21,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 25,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) false 23,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 24,[((-279/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 8,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 10,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,7) true 45,[((-11429/62500),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,5) true 4,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (2,8,7,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,9]),(1,[5,8]),((-1),[8,11]),(1,[9,10])]⟩]

def polynomialsRootpppppmm : List Polynomial := factorsRootpppppmm.map PhysicalFactor.polynomial

theorem factorsRootpppppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmm) : ∀ p ∈ polynomialsRootpppppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppppmm_sound S hp) (signsRootpppppmm_sound S hp) (recordsRootpppppmm_sound S hp)
  decide +kernel

def midRootpppppmm : Box := [((528203/1000000),(410413/500000)),((104617/250000),(632337/1000000)),((65389/125000),(410413/500000)),((46647/125000),(632337/1000000)),((113291/1000000),(405743/1000000)),((147073/1000000),(131673/250000)),((156321/500000),(199129/250000)),((37733/200000),(601883/1000000)),((9821/40000),(160869/200000)),((148127/500000),(86261/100000)),((459877/500000),1),((363811/1000000),(9588/15625)),((113291/1000000),(240923/1000000)),((431273/500000),1)]

def boxRootpppppmm : Box := [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((198303/500000),(305097/500000)),((114467/1000000),(5957/15625)),((76203/500000),(507593/1000000)),((7133/20000),(197451/250000)),((37733/200000),(30209/62500)),((67223/250000),(45441/62500)),((329273/1000000),(84243/100000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

def cutsRootpppppmm : List Cut := [
   ⟨0,2,true,(523733/1000000)⟩,
   ⟨3,1,false,(306031/500000)⟩,
   ⟨3,10,true,(925201/1000000)⟩,
   ⟨3,11,true,(368533/1000000)⟩,
   ⟨3,12,false,(117593/500000)⟩,
   ⟨3,13,true,(871377/1000000)⟩,
   ⟨14,5,true,(30389/200000)⟩,
   ⟨11,4,false,(192731/500000)⟩,
   ⟨11,5,false,(129237/250000)⟩,
   ⟨7,6,false,(397191/500000)⟩,
   ⟨10,3,true,(393637/1000000)⟩,
   ⟨10,7,false,(62829/125000)⟩,
   ⟨13,9,true,(298767/1000000)⟩,
   ⟨5,8,false,(200323/250000)⟩,
   ⟨4,6,true,(349161/1000000)⟩,
   ⟨2,8,true,(260483/1000000)⟩,
   ⟨9,8,false,(771659/1000000)⟩,
   ⟨6,9,false,(429123/500000)⟩,
   ⟨17,3,false,(306031/500000)⟩,
   ⟨19,9,true,(80827/250000)⟩,
   ⟨0,2,true,(105691/200000)⟩,
   ⟨12,0,false,(406771/500000)⟩,
   ⟨16,4,true,(57157/500000)⟩,
   ⟨11,4,false,(383433/1000000)⟩,
   ⟨11,5,false,(509653/1000000)⟩,
   ⟨10,7,false,(243821/500000)⟩,
   ⟨1,6,false,(158811/200000)⟩,
   ⟨8,9,false,(854699/1000000)⟩,
   ⟨4,6,true,(354411/1000000)⟩,
   ⟨2,8,true,(131627/500000)⟩,
   ⟨9,8,false,(185243/250000)⟩,
   ⟨18,0,true,(105691/200000)⟩,
   ⟨18,2,false,(406771/500000)⟩,
   ⟨19,9,true,(162563/500000)⟩,
   ⟨15,12,true,(57157/500000)⟩,
   ⟨3,1,false,(610437/1000000)⟩,
   ⟨3,10,true,(925829/1000000)⟩,
   ⟨3,11,true,(369773/1000000)⟩,
   ⟨3,13,true,(109057/125000)⟩,
   ⟨12,0,false,(813159/1000000)⟩,
   ⟨14,5,true,(152349/1000000)⟩,
   ⟨16,4,true,(1787/15625)⟩,
   ⟨11,4,false,(381701/1000000)⟩,
   ⟨11,5,false,(508461/1000000)⟩,
   ⟨7,6,false,(24701/31250)⟩,
   ⟨10,3,true,(19811/50000)⟩,
   ⟨10,7,false,(242591/500000)⟩,
   ⟨8,9,false,(846191/1000000)⟩,
   ⟨4,6,true,(4449/12500)⟩,
   ⟨2,8,true,(133707/500000)⟩,
   ⟨9,8,false,(366173/500000)⟩,
   ⟨18,2,false,(813159/1000000)⟩,
   ⟨17,3,false,(610437/1000000)⟩,
   ⟨19,9,true,(164159/500000)⟩,
   ⟨15,12,true,(1787/15625)⟩,
   ⟨0,2,true,(105939/200000)⟩,
   ⟨3,1,false,(38147/62500)⟩,
   ⟨3,10,true,(462931/500000)⟩,
   ⟨3,11,true,(184919/500000)⟩,
   ⟨3,13,true,(872513/1000000)⟩,
   ⟨12,0,false,(812527/1000000)⟩,
   ⟨14,5,true,(152371/1000000)⟩,
   ⟨16,4,true,(114457/1000000)⟩,
   ⟨11,4,false,(381437/1000000)⟩,
   ⟨11,5,false,(253893/500000)⟩,
   ⟨7,6,false,(39511/50000)⟩,
   ⟨10,3,true,(396357/1000000)⟩,
   ⟨10,7,false,(241891/500000)⟩,
   ⟨8,9,false,(843857/1000000)⟩,
   ⟨4,6,true,(178221/500000)⟩,
   ⟨2,8,true,(26829/100000)⟩,
   ⟨9,8,false,(18217/25000)⟩,
   ⟨18,0,true,(105939/200000)⟩,
   ⟨18,2,false,(812527/1000000)⟩,
   ⟨17,3,false,(38147/62500)⟩,
   ⟨19,9,true,(16443/50000)⟩,
   ⟨15,12,true,(114457/1000000)⟩,
   ⟨0,2,true,(3311/6250)⟩,
   ⟨3,1,false,(61021/100000)⟩,
   ⟨3,10,true,(925917/1000000)⟩,
   ⟨3,11,true,(369947/1000000)⟩,
   ⟨3,13,true,(872607/1000000)⟩,
   ⟨12,0,false,(812461/1000000)⟩,
   ⟨14,5,true,(76203/500000)⟩,
   ⟨16,4,true,(114467/1000000)⟩,
   ⟨11,4,false,(381277/1000000)⟩,
   ⟨11,5,false,(7932/15625)⟩,
   ⟨7,6,false,(789869/1000000)⟩,
   ⟨10,3,true,(198291/500000)⟩,
   ⟨10,7,false,(241749/500000)⟩,
   ⟨8,9,false,(842859/1000000)⟩,
   ⟨4,6,true,(356597/1000000)⟩,
   ⟨2,8,true,(13437/50000)⟩,
   ⟨9,8,false,(18189/25000)⟩,
   ⟨18,0,true,(3311/6250)⟩,
   ⟨18,2,false,(812461/1000000)⟩,
   ⟨17,3,false,(61021/100000)⟩,
   ⟨19,9,true,(164593/500000)⟩,
   ⟨15,12,true,(114467/1000000)⟩,
   ⟨0,2,true,(529869/1000000)⟩,
   ⟨3,1,false,(305097/500000)⟩,
   ⟨3,11,true,(369959/1000000)⟩,
   ⟨3,13,true,(872617/1000000)⟩,
   ⟨12,0,false,(812403/1000000)⟩,
   ⟨11,4,false,(5957/15625)⟩,
   ⟨11,5,false,(507593/1000000)⟩,
   ⟨7,6,false,(98729/125000)⟩,
   ⟨10,3,true,(198303/500000)⟩,
   ⟨10,7,false,(483363/1000000)⟩,
   ⟨8,9,false,(842557/1000000)⟩,
   ⟨4,6,true,(7133/20000)⟩,
   ⟨2,8,true,(33607/125000)⟩,
   ⟨9,8,false,(72717/100000)⟩,
   ⟨18,0,true,(529869/1000000)⟩,
   ⟨18,2,false,(812403/1000000)⟩,
   ⟨17,3,false,(305097/500000)⟩,
   ⟨19,9,true,(164627/500000)⟩,
   ⟨0,2,true,(529881/1000000)⟩,
   ⟨7,6,false,(197451/250000)⟩,
   ⟨10,7,false,(30209/62500)⟩,
   ⟨8,9,false,(105307/125000)⟩,
   ⟨2,8,true,(67223/250000)⟩,
   ⟨9,8,false,(72707/100000)⟩,
   ⟨18,0,true,(529881/1000000)⟩,
   ⟨19,9,true,(329273/1000000)⟩,
   ⟨8,9,false,(84243/100000)⟩,
   ⟨9,8,false,(45441/62500)⟩]

theorem midRootpppppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmm) : midRootpppppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmm) : boxRootpppppmm.Holds x := by
  have hb := midRootpppppmm_sound S hp
  have hf := factorsRootpppppmm_sound S hp
  have b0 : Box.Holds [((105691/200000),(406771/500000)),((104617/250000),(306031/500000)),((105691/200000),(410413/500000)),((393637/1000000),(306031/500000)),((57157/500000),(383433/1000000)),((30389/200000),(509653/1000000)),((354411/1000000),(158811/200000)),((37733/200000),(243821/500000)),((131627/500000),(185243/250000)),((80827/250000),(854699/1000000)),((925201/1000000),1),((368533/1000000),(9588/15625)),((113291/1000000),(117593/500000)),((871377/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppppmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((105691/200000),(812527/1000000)),((104617/250000),(38147/62500)),((105939/200000),(813159/1000000)),((19811/50000),(610437/1000000)),((114457/1000000),(381437/1000000)),((152371/1000000),(508461/1000000)),((4449/12500),(24701/31250)),((37733/200000),(242591/500000)),((133707/500000),(366173/500000)),((164159/500000),(846191/1000000)),((462931/500000),1),((184919/500000),(9588/15625)),((1787/15625),(117593/500000)),((872513/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppppmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((3311/6250),(812461/1000000)),((104617/250000),(61021/100000)),((3311/6250),(812461/1000000)),((198291/500000),(38147/62500)),((114467/1000000),(381277/1000000)),((76203/500000),(7932/15625)),((356597/1000000),(789869/1000000)),((37733/200000),(241749/500000)),((13437/50000),(18189/25000)),((16443/50000),(842859/1000000)),((925917/1000000),1),((369947/1000000),(9588/15625)),((114457/1000000),(117593/500000)),((872607/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpppppmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((198303/500000),(305097/500000)),((114467/1000000),(5957/15625)),((76203/500000),(507593/1000000)),((7133/20000),(197451/250000)),((37733/200000),(30209/62500)),((67223/250000),(45441/62500)),((329273/1000000),(84243/100000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpppppmm.drop 96).take 31) (by decide +kernel)
  exact b3

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
