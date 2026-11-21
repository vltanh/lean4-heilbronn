module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmpm

/-! Exact signed and affine deductions for rootppmmmpmm. -/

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

def pathRootppmmmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) true,Bracket.fact (6,8,9) false,Bracket.fact (2,4,6) false]

def inputRootppmmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmm) : inputRootppmmmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmpmm) (by decide +kernel) hp))) (boxRootppmmmpm_sound S (scope_sound (earlier := pathRootppmmmpm) (later := pathRootppmmmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmpmm : List SignStep := [
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 3 4 true ⟨(0,2,6),[],4,Bracket.fact (6,0,4) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 3 4 true ⟨(0,6,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,6,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,3,4),[6],7,Bracket.fact (4,2,7) false⟩ true (155344511157/250000000000) .box,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true)]

def tableRootppmmmpmm : List SFact := conclusions (initial ++ pathRootppmmmpmm) traceRootppmmmpmm

theorem signsRootppmmmpmm_checked :
    replaySigns inputRootppmmmpmm (initial ++ pathRootppmmmpmm) traceRootppmmmpmm = some tableRootppmmmpmm := by decide +kernel

theorem signsRootppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmm) : AllHold (SFact.Holds V) tableRootppmmmpmm :=
  S.stage_signs hp (inputRootppmmmpmm_sound S hp) signsRootppmmmpmm_checked

def seedsRootppmmmpmm : List (Seed × ℚ) := [
   ]

def ancestorsRootppmmmpmm : Array Endpoint := #[
   ]

theorem seedsRootppmmmpmm_checked :
    (seedsRootppmmmpmm.all (fun (b,v) => b.check inputRootppmmmpmm tableRootppmmmpmm ancestorsRootppmmmpmm v)) = true := by decide +kernel

def stepsRootppmmmpmm : List AreaStep := [
   ]

def recordsRootppmmmpmm : Array Endpoint := recordsThrough seedsRootppmmmpmm stepsRootppmmmpmm 0

theorem recordsRootppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmm) : RecordsHold A recordsRootppmmmpmm := by
  have hsigns := signsRootppmmmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmpmm_sound S hp) records_empty seedsRootppmmmpmm_checked
  exact hbase

theorem terminalRootppmmmpmm_checked : pluckerConflict tableRootppmmmpmm ⟨4,0,2,6,7⟩ = true := by decide +kernel

theorem caseRootppmmmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmpmm) : False :=
  pluckerConflict_false (signsRootppmmmpmm_sound S hp) terminalRootppmmmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
