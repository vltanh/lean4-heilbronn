module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootmppmmmp

/-! Exact signed and affine deductions for rootmppmmmpp. -/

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

def pathRootmppmmmpp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) false,Bracket.fact (0,4,7) true,Bracket.fact (0,5,6) true]

def inputRootmppmmmpp : Box := [((528551/1000000),(10997/12500)),((528551/1000000),(879439/1000000)),((132077/250000),(879759/1000000)),((528551/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(349561/500000)),((37733/200000),(600449/1000000)),((24917/125000),(598909/1000000)),((410691/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootmppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpp) : inputRootmppmmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootmppmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmmpp) (by decide +kernel) hp))) (boxRootmppmmmp_sound S (scope_sound (earlier := pathRootmppmmmp) (later := pathRootmppmmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootmppmmmpp : List SignStep := [
   .box (0,6,9) true (24223196837/500000000000),
   .box (0,7,8) false (37449069831/500000000000),
   .box (1,3,5) false (71595933673/1000000000000),
   .box (1,3,6) false (36033943323/500000000000),
   .box (1,4,5) false (259911929/20000000000),
   .box (2,3,5) true (27968220839/1000000000000),
   .box (2,4,5) true (4423/50000),
   .box (2,4,7) true (35179/500000),
   .box (3,5,9) false (-13401760291/250000000000),
   .box (3,6,9) false (-13982346229/500000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,6,8) true (9880234267/125000000000),
   .box (4,7,8) true (11847706229/500000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,7),[],0,Bracket.fact (7,3,0) false⟩,
   .extreme 0 2 true ⟨(4,6,7),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .capacity ⟨(1,2,9),[6],7,Bracket.fact (2,9,7) false⟩ true (655345532673/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) true)]

def tableRootmppmmmpp : List SFact := conclusions (initial ++ pathRootmppmmmpp) traceRootmppmmmpp

theorem signsRootmppmmmpp_checked :
    replaySigns inputRootmppmmmpp (initial ++ pathRootmppmmmpp) traceRootmppmmmpp = some tableRootmppmmmpp := by decide +kernel

theorem signsRootmppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpp) : AllHold (SFact.Holds V) tableRootmppmmmpp :=
  S.stage_signs hp (inputRootmppmmmpp_sound S hp) signsRootmppmmmpp_checked

def seedsRootmppmmmpp : List (Seed × ℚ) := [
   ]

def ancestorsRootmppmmmpp : Array Endpoint := #[
   ]

theorem seedsRootmppmmmpp_checked :
    (seedsRootmppmmmpp.all (fun (b,v) => b.check inputRootmppmmmpp tableRootmppmmmpp ancestorsRootmppmmmpp v)) = true := by decide +kernel

def stepsRootmppmmmpp : List AreaStep := [
   ]

def recordsRootmppmmmpp : Array Endpoint := recordsThrough seedsRootmppmmmpp stepsRootmppmmmpp 0

theorem recordsRootmppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpp) : RecordsHold A recordsRootmppmmmpp := by
  have hsigns := signsRootmppmmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmmpp_sound S hp) records_empty seedsRootmppmmmpp_checked
  exact hbase

theorem terminalRootmppmmmpp_checked : pluckerConflict tableRootmppmmmpp ⟨0,1,5,6,7⟩ = true := by decide +kernel

theorem caseRootmppmmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmmmpp) : False :=
  pluckerConflict_false (signsRootmppmmmpp_sound S hp) terminalRootmppmmmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
