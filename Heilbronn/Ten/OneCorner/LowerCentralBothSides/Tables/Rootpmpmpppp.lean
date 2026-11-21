module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmpmppp

/-! Exact signed and affine deductions for rootpmpmpppp. -/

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

def pathRootpmpmpppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,5) true]

def inputRootpmpmpppp : Box := [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((160019/1000000),(297279/500000)),((154709/1000000),(31563/62500)),((393777/1000000),(94789/125000)),((553163/1000000),(430813/500000)),((3022/15625),(639409/1000000)),((179821/500000),(750083/1000000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(227731/500000)),((420719/500000),1)]

theorem inputRootpmpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppp) : inputRootpmpmpppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmpmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmpppp) (by decide +kernel) hp))) (boxRootpmpmppp_sound S (scope_sound (earlier := pathRootpmpmppp) (later := pathRootpmpmpppp) (by decide +kernel) hp))
  exact b₀

def traceRootpmpmpppp : List SignStep := [
   .box (0,3,6) true (4961033/1250000000),
   .box (0,5,8) false (1166673559/100000000000),
   .box (0,6,8) false (-17754825467/62500000000),
   .box (0,6,9) true (30549484943/500000000000),
   .box (0,7,8) false (-29963973403/200000000000),
   .box (1,3,5) false (-706464611/125000000000),
   .box (1,4,5) false (-10897897051/62500000000),
   .box (1,5,6) true (45691961499/1000000000000),
   .box (1,6,8) false (4450006407/62500000000),
   .box (2,3,5) true (-78651406933/1000000000000),
   .box (2,4,5) true (-13793/200000),
   .box (2,4,7) true (-12057/500000),
   .box (3,5,9) false (-19528495487/250000000000),
   .box (4,5,8) true (-139957283251/1000000000000),
   .box (4,6,8) true (59995318011/1000000000000),
   .box (4,7,8) true (-62507840559/1000000000000),
   .box (5,6,8) false (541090271/8000000000),
   .extreme 0 2 true ⟨(1,5,6),[],2,Bracket.fact (5,6,2) false⟩,
   .extreme 8 3 true ⟨(1,5,6),[],3,Bracket.fact (5,6,3) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (39909666181/62500000000) .box,
   .capacity ⟨(1,3,4),[6],7,Bracket.fact (1,3,7) false⟩ true (8883030837/15625000000) .box,
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (286167296367/500000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true),
   .capacity ⟨(0,1,4),[5,7],6,Bracket.fact (4,0,6) true⟩ false (46565542639/62500000000) .box,
   .capacity ⟨(0,1,6),[7],5,Bracket.fact (6,0,5) true⟩ false (82957152653/125000000000) .box,
   .capacity ⟨(1,4,5),[7],6,Bracket.fact (4,5,6) true⟩ false (2750230269/4000000000) .box]

def tableRootpmpmpppp : List SFact := conclusions (initial ++ pathRootpmpmpppp) traceRootpmpmpppp

theorem signsRootpmpmpppp_checked :
    replaySigns inputRootpmpmpppp (initial ++ pathRootpmpmpppp) traceRootpmpmpppp = some tableRootpmpmpppp := by decide +kernel

theorem signsRootpmpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppp) : AllHold (SFact.Holds V) tableRootpmpmpppp :=
  S.stage_signs hp (inputRootpmpmpppp_sound S hp) signsRootpmpmpppp_checked

def seedsRootpmpmpppp : List (Seed × ℚ) := [
   ]

def ancestorsRootpmpmpppp : Array Endpoint := #[
   ]

theorem seedsRootpmpmpppp_checked :
    (seedsRootpmpmpppp.all (fun (b,v) => b.check inputRootpmpmpppp tableRootpmpmpppp ancestorsRootpmpmpppp v)) = true := by decide +kernel

def stepsRootpmpmpppp : List AreaStep := [
   ]

def recordsRootpmpmpppp : Array Endpoint := recordsThrough seedsRootpmpmpppp stepsRootpmpmpppp 0

theorem recordsRootpmpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppp) : RecordsHold A recordsRootpmpmpppp := by
  have hsigns := signsRootpmpmpppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmpppp_sound S hp) records_empty seedsRootpmpmpppp_checked
  exact hbase

theorem terminalRootpmpmpppp_checked : pluckerConflict tableRootpmpmpppp ⟨0,1,4,5,6⟩ = true := by decide +kernel

theorem caseRootpmpmpppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmpmpppp) : False :=
  pluckerConflict_false (signsRootpmpmpppp_sound S hp) terminalRootpmpmpppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
