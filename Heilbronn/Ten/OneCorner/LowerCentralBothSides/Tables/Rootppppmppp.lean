module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmpp

/-! Exact signed and affine deductions for rootppppmppp. -/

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

def pathRootppppmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) true]

def inputRootppppmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((109079/500000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppp) : inputRootppppmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppp) (by decide +kernel) hp))) (boxRootppppmpp_sound S (scope_sound (earlier := pathRootppppmpp) (later := pathRootppppmppp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppp : List SignStep := [
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,4) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,2,4) false),
   .plucker ⟨7,1,2,4,5⟩ (Bracket.fact (7,4,5) true)]

def tableRootppppmppp : List SFact := conclusions (initial ++ pathRootppppmppp) traceRootppppmppp

theorem signsRootppppmppp_checked :
    replaySigns inputRootppppmppp (initial ++ pathRootppppmppp) traceRootppppmppp = some tableRootppppmppp := by decide +kernel

theorem signsRootppppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppp) : AllHold (SFact.Holds V) tableRootppppmppp :=
  S.stage_signs hp (inputRootppppmppp_sound S hp) signsRootppppmppp_checked

def seedsRootppppmppp : List (Seed × ℚ) := [
   ]

def ancestorsRootppppmppp : Array Endpoint := #[
   ]

theorem seedsRootppppmppp_checked :
    (seedsRootppppmppp.all (fun (b,v) => b.check inputRootppppmppp tableRootppppmppp ancestorsRootppppmppp v)) = true := by decide +kernel

def stepsRootppppmppp : List AreaStep := [
   ]

def recordsRootppppmppp : Array Endpoint := recordsThrough seedsRootppppmppp stepsRootppppmppp 0

theorem recordsRootppppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppp) : RecordsHold A recordsRootppppmppp := by
  have hsigns := signsRootppppmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppp_sound S hp) records_empty seedsRootppppmppp_checked
  exact hbase

theorem terminalRootppppmppp_checked : triangleConflict inputRootppppmppp tableRootppppmppp (2,3,4) true [6,7] (155344511157/250000000000) .box = true := by decide +kernel

theorem caseRootppppmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppp) : False :=
  S.triangle_conflict (inputRootppppmppp_sound S hp) (signsRootppppmppp_sound S hp) terminalRootppppmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
