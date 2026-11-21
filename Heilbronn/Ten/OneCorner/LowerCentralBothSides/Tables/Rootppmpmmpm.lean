module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmmp

/-! Exact signed and affine deductions for rootppmpmmpm. -/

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

def pathRootppmpmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) false,Bracket.fact (2,4,6) true,Bracket.fact (2,6,7) false]

def inputRootppmpmmpm : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(600433/1000000)),((153713/1000000),(292323/500000)),((318439/1000000),(30557/40000)),((46023/200000),(745679/1000000)),((216033/1000000),(857179/1000000)),((127747/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(328819/1000000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

theorem inputRootppmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmpm) : inputRootppmpmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmmpm) (by decide +kernel) hp))) (boxRootppmpmmp_sound S (scope_sound (earlier := pathRootppmpmmp) (later := pathRootppmpmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmmpm : List SignStep := [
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
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,7,9) true),
   .capacity ⟨(3,8,9),[6],7,Bracket.fact (9,3,7) true⟩ false (325214468211/500000000000) .box,
   .capacity ⟨(4,8,9),[6],7,Bracket.fact (4,8,7) true⟩ false (346064771071/500000000000) .box,
   .capacity ⟨(5,7,8),[6],4,Bracket.fact (5,7,4) true⟩ false (41724162261/62500000000) .box,
   .plucker ⟨4,0,1,7,8⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,2,7) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false)]

def tableRootppmpmmpm : List SFact := conclusions (initial ++ pathRootppmpmmpm) traceRootppmpmmpm

theorem signsRootppmpmmpm_checked :
    replaySigns inputRootppmpmmpm (initial ++ pathRootppmpmmpm) traceRootppmpmmpm = some tableRootppmpmmpm := by decide +kernel

theorem signsRootppmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmpm) : AllHold (SFact.Holds V) tableRootppmpmmpm :=
  S.stage_signs hp (inputRootppmpmmpm_sound S hp) signsRootppmpmmpm_checked

def seedsRootppmpmmpm : List (Seed × ℚ) := [
   ]

def ancestorsRootppmpmmpm : Array Endpoint := #[
   ]

theorem seedsRootppmpmmpm_checked :
    (seedsRootppmpmmpm.all (fun (b,v) => b.check inputRootppmpmmpm tableRootppmpmmpm ancestorsRootppmpmmpm v)) = true := by decide +kernel

def stepsRootppmpmmpm : List AreaStep := [
   ]

def recordsRootppmpmmpm : Array Endpoint := recordsThrough seedsRootppmpmmpm stepsRootppmpmmpm 0

theorem recordsRootppmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmpm) : RecordsHold A recordsRootppmpmmpm := by
  have hsigns := signsRootppmpmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmmpm_sound S hp) records_empty seedsRootppmpmmpm_checked
  exact hbase

theorem terminalRootppmpmmpm_checked : triangleConflict inputRootppmpmmpm tableRootppmpmmpm (3,4,5) true [6,7] (690115016771/1000000000000) .box = true := by decide +kernel

theorem caseRootppmpmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpmmpm) : False :=
  S.triangle_conflict (inputRootppmpmmpm_sound S hp) (signsRootppmpmmpm_sound S hp) terminalRootppmpmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
