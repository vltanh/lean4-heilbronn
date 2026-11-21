module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Stages

/-! Exact signed and affine deductions for rootppmmppp. -/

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

def pathRootppmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) true,Bracket.fact (6,7,9) true,Bracket.fact (6,7,8) true]

def inputRootppmmppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppp) : inputRootppmmppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootppmmppp : List SignStep := [
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 2 8 true ⟨(6,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,0,8) false),
   .plucker ⟨6,1,2,7,8⟩ (Bracket.fact (6,2,7) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,3,7) false),
   .plucker ⟨6,1,4,7,8⟩ (Bracket.fact (6,4,7) false),
   .plucker ⟨6,1,5,7,8⟩ (Bracket.fact (6,5,7) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,0,5) true),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,0,8) false),
   .plucker ⟨7,0,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,1,2,6,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨8,0,1,5,6⟩ (Bracket.fact (8,0,5) true),
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (3,5,0) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 0 2 true ⟨(3,6,7),[],0,Bracket.fact (3,6,0) false⟩,
   .extreme 0 2 true ⟨(4,5,8),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(4,6,7),[],0,Bracket.fact (4,6,0) false⟩]

def tableRootppmmppp : List SFact := conclusions (initial ++ pathRootppmmppp) traceRootppmmppp

theorem signsRootppmmppp_checked :
    replaySigns inputRootppmmppp (initial ++ pathRootppmmppp) traceRootppmmppp = some tableRootppmmppp := by decide +kernel

theorem signsRootppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppp) : AllHold (SFact.Holds V) tableRootppmmppp :=
  S.stage_signs hp (inputRootppmmppp_sound S hp) signsRootppmmppp_checked

def seedsRootppmmppp : List (Seed × ℚ) := [
   ]

def ancestorsRootppmmppp : Array Endpoint := #[
   ]

theorem seedsRootppmmppp_checked :
    (seedsRootppmmppp.all (fun (b,v) => b.check inputRootppmmppp tableRootppmmppp ancestorsRootppmmppp v)) = true := by decide +kernel

def stepsRootppmmppp : List AreaStep := [
   ]

def recordsRootppmmppp : Array Endpoint := recordsThrough seedsRootppmmppp stepsRootppmmppp 0

theorem recordsRootppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppp) : RecordsHold A recordsRootppmmppp := by
  have hsigns := signsRootppmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmppp_sound S hp) records_empty seedsRootppmmppp_checked
  exact hbase

theorem terminalRootppmmppp_checked : triangleConflict inputRootppmmppp tableRootppmmppp (0,2,3) true [5,6,7] (804609/1000000) .box = true := by decide +kernel

theorem caseRootppmmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmppp) : False :=
  S.triangle_conflict (inputRootppmmppp_sound S hp) (signsRootppmmppp_sound S hp) terminalRootppmmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
