module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Stages

/-! Exact signed and affine deductions for rootmmpmm. -/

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

def pathRootmmpmm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) false,Bracket.fact (3,6,7) true,Bracket.fact (0,5,6) false,Bracket.fact (1,6,7) false]

def inputRootmmpmm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmm) : inputRootmmpmm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmmpmm : List SignStep := [
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,6,8),[],9,Bracket.fact (6,8,9) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,2,6,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,2,3,7⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨7,0,2,3,6⟩ (Bracket.fact (7,0,3) true),
   .plucker ⟨8,0,4,6,7⟩ (Bracket.fact (8,4,7) true),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,7,9) false),
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false)]

def tableRootmmpmm : List SFact := conclusions (initial ++ pathRootmmpmm) traceRootmmpmm

theorem signsRootmmpmm_checked :
    replaySigns inputRootmmpmm (initial ++ pathRootmmpmm) traceRootmmpmm = some tableRootmmpmm := by decide +kernel

theorem signsRootmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmm) : AllHold (SFact.Holds V) tableRootmmpmm :=
  S.stage_signs hp (inputRootmmpmm_sound S hp) signsRootmmpmm_checked

def seedsRootmmpmm : List (Seed × ℚ) := [
   (.cost (0,1,6) false [5,7],(347/500)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,9) true [6,7],(347/500)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(897/1000)),
   (.cap (1,2,4) true .box,(897/1000)),
   (.cap (1,2,9) true .box,(897/1000))]

def ancestorsRootmmpmm : Array Endpoint := #[
   ]

theorem seedsRootmmpmm_checked :
    (seedsRootmmpmm.all (fun (b,v) => b.check inputRootmmpmm tableRootmmpmm ancestorsRootmmpmm v)) = true := by decide +kernel

def stepsRootmmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [9,4,3],⟨126,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [10,5,1],⟨169,false,(21/40)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [2,0,11,7,6],⟨169,true,(227459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [2,0,11,7,12],⟨12,true,(348601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [2,8,7],⟨12,false,(623/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [2,14,7],⟨29,true,(622601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [5,10,13],⟨126,false,(576541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [17,7,12,15,0],⟨129,false,(164041/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [2,0,12,15,7],⟨126,true,(184001/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [2,0,17,7,15],⟨169,true,(96103/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [2,0,17,7,12],⟨12,true,(456169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [5,21,19,16,18],⟨26,true,(165533/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,6))) [22,15,0],⟨126,true,(201033/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [5,18,20],⟨126,false,(342793/1000000)⟩⟩]

def recordsRootmmpmm : Array Endpoint := recordsThrough seedsRootmmpmm stepsRootmmpmm 14

theorem recordsRootmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmm) : RecordsHold A recordsRootmmpmm := by
  have hsigns := signsRootmmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmmpmm_sound S hp) records_empty seedsRootmmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmmpmm stepsRootmmpmm 14) :=
    S.run_area hsigns hbase (ss := (stepsRootmmpmm.drop 0).take 14) (by decide +kernel)
  exact h0

def endRootmmpmm : ScalarEnd := .interval 23 24

theorem terminalRootmmpmm_checked : endRootmmpmm.check tableRootmmpmm recordsRootmmpmm = true := by decide +kernel

theorem caseRootmmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmmpmm) : False :=
  S.scalar_end (signsRootmmpmm_sound S hp) (recordsRootmmpmm_sound S hp) terminalRootmmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
