module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmmm

/-! Exact signed and affine deductions for rootppppmmmmm. -/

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

def pathRootppppmmmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (3,6,7) false,Bracket.fact (0,3,5) false]

def inputRootppppmmmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((403619/1000000),(10993/12500)),((54657/500000),(26023/50000)),((154331/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(144503/250000)),((62493/125000),(857179/1000000)),((359493/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590043/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmm) : inputRootppppmmmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmm) (by decide +kernel) hp))) (boxRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmmmm : List SignStep := [
   .box (0,5,9) true (83025660477/1000000000000),
   .box (0,6,9) true (-10658784961/100000000000),
   .box (0,7,9) true (-23641866277/125000000000),
   .box (1,4,5) false (5782249051/500000000000),
   .box (2,3,5) true (-5008791/250000000000),
   .box (3,5,9) false (-70216647/1562500000),
   .box (3,6,9) false (6318166877/200000000000),
   .box (4,5,8) true (-2989270817/500000000000),
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,7,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,3,4),[7],6,Bracket.fact (4,2,6) false⟩ true (594595541391/1000000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,0,6) true),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,1,3,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .capacity ⟨(0,2,3),[5,6],7,Bracket.fact (3,0,7) false⟩ true (773694375201/1000000000000) .box,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box]

def tableRootppppmmmmm : List SFact := conclusions (initial ++ pathRootppppmmmmm) traceRootppppmmmmm

theorem signsRootppppmmmmm_checked :
    replaySigns inputRootppppmmmmm (initial ++ pathRootppppmmmmm) traceRootppppmmmmm = some tableRootppppmmmmm := by decide +kernel

theorem signsRootppppmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmm) : AllHold (SFact.Holds V) tableRootppppmmmmm :=
  S.stage_signs hp (inputRootppppmmmmm_sound S hp) signsRootppppmmmmm_checked

def seedsRootppppmmmmm : List (Seed × ℚ) := [
   ]

def ancestorsRootppppmmmmm : Array Endpoint := #[
   ]

theorem seedsRootppppmmmmm_checked :
    (seedsRootppppmmmmm.all (fun (b,v) => b.check inputRootppppmmmmm tableRootppppmmmmm ancestorsRootppppmmmmm v)) = true := by decide +kernel

def stepsRootppppmmmmm : List AreaStep := [
   ]

def recordsRootppppmmmmm : Array Endpoint := recordsThrough seedsRootppppmmmmm stepsRootppppmmmmm 0

theorem recordsRootppppmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmm) : RecordsHold A recordsRootppppmmmmm := by
  have hsigns := signsRootppppmmmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmmmm_sound S hp) records_empty seedsRootppppmmmmm_checked
  exact hbase

theorem terminalRootppppmmmmm_checked : pluckerConflict tableRootppppmmmmm ⟨0,1,3,5,7⟩ = true := by decide +kernel

theorem caseRootppppmmmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmmmm) : False :=
  pluckerConflict_false (signsRootppppmmmmm_sound S hp) terminalRootppppmmmmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
