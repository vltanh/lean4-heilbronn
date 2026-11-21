module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmp

/-! Exact signed and affine deductions for rootppmmmmpm. -/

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

def pathRootppmmmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) true,Bracket.fact (2,6,7) false]

def inputRootppmmmmpm : Box := [((95379/125000),(10997/12500)),((100129/200000),(879439/1000000)),((95379/125000),(879759/1000000)),((62271/125000),(10993/12500)),((10571/100000),(99871/200000)),((105749/1000000),(1161/6250)),((169933/500000),(183727/250000)),((108549/500000),(15019/25000)),((257997/1000000),(144257/200000)),((24347/62500),(19669/25000)),((356243/500000),1),((105749/1000000),(1161/6250)),((10571/100000),(133277/500000)),((179453/200000),1)]

theorem inputRootppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpm) : inputRootppmmmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmpm) (by decide +kernel) hp))) (boxRootppmmmmp_sound S (scope_sound (earlier := pathRootppmmmmp) (later := pathRootppmmmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmpm : List SignStep := [
   .box (0,4,5) false (18017117/312500000),
   .box (0,5,7) true (145009937/1562500000),
   .box (0,5,8) false (8707751393/500000000000),
   .box (0,5,9) true (-4533481211/100000000000),
   .box (0,6,8) false (-4540693887/250000000000),
   .box (0,6,9) true (-2896297709/20000000000),
   .box (0,7,8) false (-140199653/976562500),
   .box (0,7,9) true (-4355530633/200000000000),
   .box (1,3,5) false (-72159/125000),
   .box (1,3,6) false (-5071/31250),
   .box (1,4,5) false (-19539270311/62500000000),
   .box (1,5,7) true (821723723/12500000000),
   .box (1,5,8) true (-83080665727/1000000000000),
   .box (2,3,5) true (-2151624127/40000000000),
   .box (2,4,5) true (-5186703/6250000000),
   .box (2,5,6) false (1479312531/50000000000),
   .box (2,5,7) false (55714713/1250000000),
   .box (2,5,9) false (57764523/800000000),
   .box (3,5,9) false (-490600919597/1000000000000),
   .box (3,6,9) false (-38650460937/250000000000),
   .box (3,7,9) false (-647721499/40000000000),
   .box (4,5,8) true (-80090814473/500000000000),
   .box (5,6,8) false (6081775101/1000000000000),
   .box (5,7,8) false (-12061548907/500000000000),
   .box (5,8,9) true (-6007392103/50000000000),
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 9 1 true ⟨(2,5,6),[],1,Bracket.fact (5,6,1) true⟩,
   .extreme 4 9 true ⟨(2,5,7),[],9,Bracket.fact (5,7,9) true⟩]

def tableRootppmmmmpm : List SFact := conclusions (initial ++ pathRootppmmmmpm) traceRootppmmmmpm

theorem signsRootppmmmmpm_checked :
    replaySigns inputRootppmmmmpm (initial ++ pathRootppmmmmpm) traceRootppmmmmpm = some tableRootppmmmmpm := by decide +kernel

theorem signsRootppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpm) : AllHold (SFact.Holds V) tableRootppmmmmpm :=
  S.stage_signs hp (inputRootppmmmmpm_sound S hp) signsRootppmmmmpm_checked

def seedsRootppmmmmpm : List (Seed × ℚ) := [
   ]

def ancestorsRootppmmmmpm : Array Endpoint := #[
   ]

theorem seedsRootppmmmmpm_checked :
    (seedsRootppmmmmpm.all (fun (b,v) => b.check inputRootppmmmmpm tableRootppmmmmpm ancestorsRootppmmmmpm v)) = true := by decide +kernel

def stepsRootppmmmmpm : List AreaStep := [
   ]

def recordsRootppmmmmpm : Array Endpoint := recordsThrough seedsRootppmmmmpm stepsRootppmmmmpm 0

theorem recordsRootppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmpm) : RecordsHold A recordsRootppmmmmpm := by
  have hsigns := signsRootppmmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmpm_sound S hp) records_empty seedsRootppmmmmpm_checked
  exact hbase

theorem terminalRootppmmmmpm_checked : triangleConflict inputRootppmmmmpm tableRootppmmmmpm (0,2,7) true [5,6] (17297685691/25000000000) .box = true := by decide +kernel

theorem caseRootppmmmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmmpm) : False :=
  S.triangle_conflict (inputRootppmmmmpm_sound S hp) (signsRootppmmmmpm_sound S hp) terminalRootppmmmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
