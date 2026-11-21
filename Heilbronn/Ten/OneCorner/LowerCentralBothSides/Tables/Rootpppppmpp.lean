module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppppmp

/-! Exact signed and affine deductions for rootpppppmpp. -/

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

def pathRootpppppmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) true,Bracket.fact (3,5,7) false,Bracket.fact (4,6,7) true,Bracket.fact (2,6,7) true]

def inputRootpppppmpp : Box := [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((46647/125000),(305097/500000)),((114467/1000000),(365327/1000000)),((76203/500000),(507593/1000000)),((40339/125000),(197451/250000)),((37733/200000),(18149/31250)),((214641/500000),(197451/250000)),((103203/250000),(195119/250000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

theorem inputRootpppppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpp) : inputRootpppppmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmpp) (by decide +kernel) hp))) (boxRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpppppmpp : List SignStep := [
   .box (0,4,6) false (494830453/15625000000),
   .box (0,4,7) false (5869971543/125000000000),
   .box (0,5,8) false (41530515681/500000000000),
   .box (0,5,9) true (19492917159/1000000000000),
   .box (0,6,9) true (-18126934307/125000000000),
   .box (0,7,9) true (-95520871229/500000000000),
   .box (1,3,5) false (-1393/62500),
   .box (1,3,6) false (50887/1000000),
   .box (1,4,5) false (-62130458261/1000000000000),
   .box (1,5,7) true (33200629347/1000000000000),
   .box (1,5,8) true (18893493199/500000000000),
   .box (2,3,5) true (-116787372213/1000000000000),
   .box (2,4,5) true (-7537774461/250000000000),
   .box (2,5,7) false (-2313592797/250000000000),
   .box (3,5,9) false (-2932143247/12500000000),
   .box (3,6,9) false (-5395923697/200000000000),
   .box (4,5,8) true (-250072988317/1000000000000),
   .box (4,6,8) true (7691501709/250000000000),
   .box (5,7,9) true (21582587/50000000000),
   .box (5,8,9) true (-4252548473/25000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(3,7,8),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(3,7,8),[],5,Bracket.fact (7,8,5) false⟩ true (31563844349/125000000000) .box,
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨6,2,4,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨7,1,2,4,5⟩ (Bracket.fact (7,4,5) true),
   .plucker ⟨8,0,2,5,7⟩ (Bracket.fact (8,0,7) false),
   .plucker ⟨8,2,6,7,9⟩ (Bracket.fact (8,6,9) false)]

def tableRootpppppmpp : List SFact := conclusions (initial ++ pathRootpppppmpp) traceRootpppppmpp

theorem signsRootpppppmpp_checked :
    replaySigns inputRootpppppmpp (initial ++ pathRootpppppmpp) traceRootpppppmpp = some tableRootpppppmpp := by decide +kernel

theorem signsRootpppppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpp) : AllHold (SFact.Holds V) tableRootpppppmpp :=
  S.stage_signs hp (inputRootpppppmpp_sound S hp) signsRootpppppmpp_checked

def seedsRootpppppmpp : List (Seed × ℚ) := [
   ]

def ancestorsRootpppppmpp : Array Endpoint := #[
   ]

theorem seedsRootpppppmpp_checked :
    (seedsRootpppppmpp.all (fun (b,v) => b.check inputRootpppppmpp tableRootpppppmpp ancestorsRootpppppmpp v)) = true := by decide +kernel

def stepsRootpppppmpp : List AreaStep := [
   ]

def recordsRootpppppmpp : Array Endpoint := recordsThrough seedsRootpppppmpp stepsRootpppppmpp 0

theorem recordsRootpppppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpp) : RecordsHold A recordsRootpppppmpp := by
  have hsigns := signsRootpppppmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppppmpp_sound S hp) records_empty seedsRootpppppmpp_checked
  exact hbase

theorem terminalRootpppppmpp_checked : triangleConflict inputRootpppppmpp tableRootpppppmpp (2,3,4) true [6,7] (154581839169/250000000000) .box = true := by decide +kernel

theorem caseRootpppppmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppppmpp) : False :=
  S.triangle_conflict (inputRootpppppmpp_sound S hp) (signsRootpppppmpp_sound S hp) terminalRootpppppmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
