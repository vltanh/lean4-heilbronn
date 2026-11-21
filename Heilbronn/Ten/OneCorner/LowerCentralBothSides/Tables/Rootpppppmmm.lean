module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppppmm

/-! Exact signed and affine deductions for rootpppppmmm. -/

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

def pathRootpppppmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) true,Bracket.fact (3,5,7) false,Bracket.fact (4,6,7) false,Bracket.fact (2,6,7) false]

def inputRootpppppmmm : Box := [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((198303/500000),(305097/500000)),((114467/1000000),(5957/15625)),((76203/500000),(507593/1000000)),((7133/20000),(197451/250000)),((37733/200000),(30209/62500)),((67223/250000),(45441/62500)),((329273/1000000),(84243/100000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

theorem inputRootpppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmm) : inputRootpppppmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmmm) (by decide +kernel) hp))) (boxRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmm) (by decide +kernel) hp))
  exact b₀

def traceRootpppppmmm : List SignStep := [
   .box (0,4,6) false (-1928637227/31250000000),
   .box (0,5,8) false (46415333217/500000000000),
   .box (0,5,9) true (19492917159/1000000000000),
   .box (0,6,9) true (-98771555533/500000000000),
   .box (0,7,9) true (-1140999637/31250000000),
   .box (1,3,5) false (-1393/62500),
   .box (1,3,6) false (-46537/1000000),
   .box (1,4,5) false (-62652666101/1000000000000),
   .box (1,5,8) true (504163807/12500000000),
   .box (1,6,8) true (83217635859/1000000000000),
   .box (2,3,5) true (-27087784203/250000000000),
   .box (2,4,5) true (-13061500917/500000000000),
   .box (2,5,6) false (42751531251/500000000000),
   .box (3,5,9) false (-7159836247/31250000000),
   .box (3,6,9) false (-53816942687/500000000000),
   .box (4,5,8) true (-243921623389/1000000000000),
   .box (4,6,8) true (-12870421449/500000000000),
   .box (5,8,9) true (-81049560451/500000000000),
   .box (6,8,9) true (2948496237/125000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 9 1 true ⟨(2,5,6),[],1,Bracket.fact (5,6,1) true⟩,
   .extreme 4 9 true ⟨(3,7,8),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (25702286571/50000000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,2,3,5⟩ (Bracket.fact (7,0,3) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,2,4) true),
   .capacity ⟨(0,2,4),[6],5,Bracket.fact (4,0,5) false⟩ true (305097/500000) .box,
   .capacity ⟨(0,2,4),[6],7,Bracket.fact (4,0,7) false⟩ true (305097/500000) .box]

def tableRootpppppmmm : List SFact := conclusions (initial ++ pathRootpppppmmm) traceRootpppppmmm

theorem signsRootpppppmmm_checked :
    replaySigns inputRootpppppmmm (initial ++ pathRootpppppmmm) traceRootpppppmmm = some tableRootpppppmmm := by decide +kernel

theorem signsRootpppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmm) : AllHold (SFact.Holds V) tableRootpppppmmm :=
  S.stage_signs hp (inputRootpppppmmm_sound S hp) signsRootpppppmmm_checked

def seedsRootpppppmmm : List (Seed × ℚ) := [
   ]

def ancestorsRootpppppmmm : Array Endpoint := #[
   ]

theorem seedsRootpppppmmm_checked :
    (seedsRootpppppmmm.all (fun (b,v) => b.check inputRootpppppmmm tableRootpppppmmm ancestorsRootpppppmmm v)) = true := by decide +kernel

def stepsRootpppppmmm : List AreaStep := [
   ]

def recordsRootpppppmmm : Array Endpoint := recordsThrough seedsRootpppppmmm stepsRootpppppmmm 0

theorem recordsRootpppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmm) : RecordsHold A recordsRootpppppmmm := by
  have hsigns := signsRootpppppmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppppmmm_sound S hp) records_empty seedsRootpppppmmm_checked
  exact hbase

theorem terminalRootpppppmmm_checked : triangleConflict inputRootpppppmmm tableRootpppppmmm (1,2,4) true [6,7] (305097/500000) .box = true := by decide +kernel

theorem caseRootpppppmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppppmmm) : False :=
  S.triangle_conflict (inputRootpppppmmm_sound S hp) (signsRootpppppmmm_sound S hp) terminalRootpppppmmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
