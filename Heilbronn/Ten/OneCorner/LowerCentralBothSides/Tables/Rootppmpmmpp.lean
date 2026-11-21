module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmmp

/-! Exact signed and affine deductions for rootppmpmmpp. -/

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

def pathRootppmpmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) false,Bracket.fact (2,4,6) true,Bracket.fact (2,6,7) true]

def inputRootppmpmmpp : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(600433/1000000)),((153713/1000000),(292323/500000)),((318439/1000000),(30557/40000)),((46023/200000),(745679/1000000)),((216033/1000000),(857179/1000000)),((127747/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(328819/1000000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

theorem inputRootppmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmpp) : inputRootppmpmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmmpp) (by decide +kernel) hp))) (boxRootppmpmmp_sound S (scope_sound (earlier := pathRootppmpmmp) (later := pathRootppmpmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmmpp : List SignStep := [
   .box (0,5,8) false (87915418109/1000000000000),
   .box (0,6,8) false (17447867737/200000000000),
   .box (0,6,9) true (72002441489/1000000000000),
   .box (0,7,8) false (-82215054567/1000000000000),
   .box (1,3,5) false (41992713/500000000),
   .box (1,4,5) false (-38661571359/500000000000),
   .box (2,3,5) true (24317713707/500000000000),
   .box (3,5,9) false (2904908307/1000000000000),
   .box (4,5,8) true (2755950487/62500000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,1,6),[5],7,Bracket.fact (1,6,7) true⟩ false (26771873853/40000000000) .box,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (11638597/20000000) .box,
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,1,2,4,7⟩ (Bracket.fact (6,4,7) true),
   .capacity ⟨(4,8,9),[6],7,Bracket.fact (8,9,7) true⟩ false (346064771071/500000000000) .box,
   .plucker ⟨7,0,3,8,9⟩ (Bracket.fact (7,3,9) true),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,6,7) true),
   .plucker ⟨9,0,6,7,8⟩ (Bracket.fact (9,6,7) false)]

def tableRootppmpmmpp : List SFact := conclusions (initial ++ pathRootppmpmmpp) traceRootppmpmmpp

theorem signsRootppmpmmpp_checked :
    replaySigns inputRootppmpmmpp (initial ++ pathRootppmpmmpp) traceRootppmpmmpp = some tableRootppmpmmpp := by decide +kernel

theorem signsRootppmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmpp) : AllHold (SFact.Holds V) tableRootppmpmmpp :=
  S.stage_signs hp (inputRootppmpmmpp_sound S hp) signsRootppmpmmpp_checked

def seedsRootppmpmmpp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(36302099/125000000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.floor (1,2,3) true,(8361403/20000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,3,9) true [7],(279/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(5723/40000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,9) true [6,7],(347/500)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(876129/1000000)),
   (.cap (0,3,9) true .box,(120064211/125000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 2,(721/1000)),
   (.cap (1,2,4) true .box,(34277/40000)),
   (.cap (1,3,9) true .box,(113164691/250000000)),
   (.cap (1,4,9) true .box,(114869187/500000000)),
   (.cap (2,4,9) true .box,(750779/1000000))]

def ancestorsRootppmpmmpp : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppmpmmp 38]

theorem seedsRootppmpmmpp_checked :
    (seedsRootppmpmmpp.all (fun (b,v) => b.check inputRootppmpmmpp tableRootppmpmmpp ancestorsRootppmpmmpp v)) = true := by decide +kernel

theorem ancestorsRootppmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmpp) : RecordsHold A ancestorsRootppmpmmpp := by
  intro i hi
  have h : i < 3 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmmpp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmmpp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppmpmmp_sound S (scope_sound (earlier := pathRootppmpmmp) (later := pathRootppmpmmpp) (by decide +kernel) hp)) 38

def stepsRootppmpmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [28,20,12],⟨126,false,(19397/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,9) 7)) [29,10,17],⟨379,false,(266659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [31,20,22],⟨469,false,(378779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,2,11,0,25],⟨129,true,(136859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [20,5,22,4,31],⟨26,true,(201943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [31,32,20,35,7],⟨269,false,(506259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,6,9⟩)) [18,22,19,20,31],⟨236,true,(27827/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [19,1,11,3,26],⟨123,true,(109453/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [19,9,38,11,27],⟨369,true,(143357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,9⟩)) [21,12,20,14,28],⟨469,true,(236047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,6⟩)) [21,16,37,30,34],⟨129,true,(102063/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [19,24,23,40,33],⟨269,true,(73009/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,4,6,7⟩)) [21,24,23,41,37],⟨479,true,(3417/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 9)) [20,11,43,8,21,9,27],⟨469,true,(238511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [24,39,23,9,43,10,29],⟨267,true,(191543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 4 6 7 9)) [24,8,44,9,45,10,29],⟨467,true,(5657/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 9)) [1,43,11,36,2,38,26],⟨126,true,(141567/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [47,13,15],⟨146,true,(13097/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [23,46,24],⟨269,true,(377543/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,9,false⟩) [28,20,49,48,42,31],⟨269,false,(360279/1000000)⟩⟩]

def recordsRootppmpmmpp : Array Endpoint := recordsThrough seedsRootppmpmmpp stepsRootppmpmmpp 20

theorem recordsRootppmpmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmpp) : RecordsHold A recordsRootppmpmmpp := by
  have hsigns := signsRootppmpmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmmpp_sound S hp) (ancestorsRootppmpmmpp_sound S hp) seedsRootppmpmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmmpp stepsRootppmpmmpp 20) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpmmpp.drop 0).take 20) (by decide +kernel)
  exact h0

def endRootppmpmmpp : ScalarEnd := .interval 50 51

theorem terminalRootppmpmmpp_checked : endRootppmpmmpp.check tableRootppmpmmpp recordsRootppmpmmpp = true := by decide +kernel

theorem caseRootppmpmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpmmpp) : False :=
  S.scalar_end (signsRootppmpmmpp_sound S hp) (recordsRootppmpmmpp_sound S hp) terminalRootppmpmmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
