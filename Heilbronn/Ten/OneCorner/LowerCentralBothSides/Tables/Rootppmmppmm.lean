module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmppm

/-! Exact signed and affine deductions for rootppmmppmm. -/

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

def pathRootppmmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) true,Bracket.fact (6,7,9) true,Bracket.fact (6,7,8) false,Bracket.fact (2,6,7) false]

def inputRootppmmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((433439/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(574223/1000000)),((134643/500000),(171459/200000)),((37733/200000),(1447/2000)),((259381/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(290939/1000000)),((417837/500000),1)]

theorem inputRootppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppmm) : inputRootppmmppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmppmm) (by decide +kernel) hp))) (boxRootppmmppm_sound S (scope_sound (earlier := pathRootppmmppm) (later := pathRootppmmppmm) (by decide +kernel) hp))
  exact b₀

def traceRootppmmppmm : List SignStep := [
   .box (0,5,9) true (78724766857/1000000000000),
   .box (0,6,9) true (-1817617783/125000000000),
   .box (0,7,9) true (6070604923/500000000000),
   .box (1,4,5) false (-940183207/100000000000),
   .box (3,5,9) false (-5629971411/200000000000),
   .box (4,5,8) true (14715859743/200000000000),
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨8,0,2,6,7⟩ (Bracket.fact (8,0,7) false),
   .plucker ⟨8,0,5,6,7⟩ (Bracket.fact (8,5,7) false),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,5,7) false)]

def tableRootppmmppmm : List SFact := conclusions (initial ++ pathRootppmmppmm) traceRootppmmppmm

theorem signsRootppmmppmm_checked :
    replaySigns inputRootppmmppmm (initial ++ pathRootppmmppmm) traceRootppmmppmm = some tableRootppmmppmm := by decide +kernel

theorem signsRootppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppmm) : AllHold (SFact.Holds V) tableRootppmmppmm :=
  S.stage_signs hp (inputRootppmmppmm_sound S hp) signsRootppmmppmm_checked

def seedsRootppmmppmm : List (Seed × ℚ) := [
   ]

def ancestorsRootppmmppmm : Array Endpoint := #[
   ]

theorem seedsRootppmmppmm_checked :
    (seedsRootppmmppmm.all (fun (b,v) => b.check inputRootppmmppmm tableRootppmmppmm ancestorsRootppmmppmm v)) = true := by decide +kernel

def stepsRootppmmppmm : List AreaStep := [
   ]

def recordsRootppmmppmm : Array Endpoint := recordsThrough seedsRootppmmppmm stepsRootppmmppmm 0

theorem recordsRootppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppmm) : RecordsHold A recordsRootppmmppmm := by
  have hsigns := signsRootppmmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmppmm_sound S hp) records_empty seedsRootppmmppmm_checked
  exact hbase

theorem terminalRootppmmppmm_checked : clusterOK tableRootppmmppmm 1 3 0 5 6 7 = true := by decide +kernel

theorem caseRootppmmppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmppmm) : False :=
  S.cluster_false (signsRootppmmppmm_sound S hp) terminalRootppmmppmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
