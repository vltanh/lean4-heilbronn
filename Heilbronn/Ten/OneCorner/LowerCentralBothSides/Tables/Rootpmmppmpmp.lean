module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmpm

/-! Exact signed and affine deductions for rootpmmppmpmp. -/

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

def pathRootpmmppmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true]

def inputRootpmmppmpmp : Box := [((404761/500000),(873339/1000000)),((313699/500000),(873339/1000000)),((18359/31250),(873339/1000000)),((313699/500000),(873339/1000000)),((181739/1000000),(118037/250000)),((199769/1000000),(509787/1000000)),((794651/1000000),(171459/200000)),((74347/250000),(693549/1000000)),((3022/15625),(118037/250000)),((432551/1000000),(724307/1000000)),((787169/1000000),1),((53241/500000),(105113/250000)),((139153/1000000),(192547/500000)),((18927/20000),1)]

theorem inputRootpmmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmp) : inputRootpmmppmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpmp) (by decide +kernel) hp))) (boxRootpmmppmpm_sound S (scope_sound (earlier := pathRootpmmppmpm) (later := pathRootpmmppmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmpmp : List SignStep := [
   .box (0,3,7) true (-5051434457/250000000000),
   .box (0,4,6) false (-188947609889/1000000000000),
   .box (0,5,8) false (8252721387/200000000000),
   .box (0,5,9) true (3040901541/125000000000),
   .box (0,6,9) true (-121234103811/250000000000),
   .box (0,7,8) false (-141975167223/1000000000000),
   .box (1,3,5) false (-24362761371/125000000000),
   .box (1,3,7) false (2452238629/125000000000),
   .box (1,4,5) false (-55667605193/250000000000),
   .box (1,5,6) true (3618326347/1000000000000),
   .box (2,3,5) true (-82820920469/500000000000),
   .box (2,4,5) true (-621/4000),
   .box (2,4,6) false (2459/31250),
   .box (2,4,7) true (-621/4000),
   .box (2,5,6) false (-19798817413/250000000000),
   .box (2,6,7) true (-15578779973/250000000000),
   .box (3,5,9) false (-23720483553/100000000000),
   .box (3,6,9) false (40090891957/1000000000000),
   .box (3,7,9) false (-71645798731/1000000000000),
   .box (4,5,6) true (-59976806213/1000000000000),
   .box (4,5,8) true (-81776768199/500000000000),
   .box (4,6,7) false (-78293956229/1000000000000),
   .box (4,7,8) true (-134022573303/1000000000000),
   .box (5,6,9) true (-8758134023/125000000000),
   .box (5,8,9) true (-806991087/250000000000),
   .box (6,7,9) false (8819044847/125000000000),
   .extreme 2 8 true ⟨(0,6,7),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 8 3 true ⟨(0,6,7),[],3,Bracket.fact (0,6,3) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩]

def tableRootpmmppmpmp : List SFact := conclusions (initial ++ pathRootpmmppmpmp) traceRootpmmppmpmp

theorem signsRootpmmppmpmp_checked :
    replaySigns inputRootpmmppmpmp (initial ++ pathRootpmmppmpmp) traceRootpmmppmpmp = some tableRootpmmppmpmp := by decide +kernel

theorem signsRootpmmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmp) : AllHold (SFact.Holds V) tableRootpmmppmpmp :=
  S.stage_signs hp (inputRootpmmppmpmp_sound S hp) signsRootpmmppmpmp_checked

def seedsRootpmmppmpmp : List (Seed × ℚ) := [
   ]

def ancestorsRootpmmppmpmp : Array Endpoint := #[
   ]

theorem seedsRootpmmppmpmp_checked :
    (seedsRootpmmppmpmp.all (fun (b,v) => b.check inputRootpmmppmpmp tableRootpmmppmpmp ancestorsRootpmmppmpmp v)) = true := by decide +kernel

def stepsRootpmmppmpmp : List AreaStep := [
   ]

def recordsRootpmmppmpmp : Array Endpoint := recordsThrough seedsRootpmmppmpmp stepsRootpmmppmpmp 0

theorem recordsRootpmmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmp) : RecordsHold A recordsRootpmmppmpmp := by
  have hsigns := signsRootpmmppmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmpmp_sound S hp) records_empty seedsRootpmmppmpmp_checked
  exact hbase

theorem terminalRootpmmppmpmp_checked : clusterOK tableRootpmmppmpmp 0 1 3 6 5 7 = true := by decide +kernel

theorem caseRootpmmppmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmpmp) : False :=
  S.cluster_false (signsRootpmmppmpmp_sound S hp) terminalRootpmmppmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
