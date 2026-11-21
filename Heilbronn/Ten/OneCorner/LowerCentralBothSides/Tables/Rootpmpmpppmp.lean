module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmpmpppm

/-! Exact signed and affine deductions for rootpmpmpppmp. -/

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

def pathRootpmpmpppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) true]

def inputRootpmpmpppmp : Box := [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((103947/500000),(576599/1000000)),((173171/1000000),(503541/1000000)),((223307/500000),(94789/125000)),((553163/1000000),(430813/500000)),((209449/1000000),(24281/40000)),((382183/1000000),(374397/500000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(227731/500000)),((420719/500000),1)]

theorem inputRootpmpmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppmp) : inputRootpmpmpppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmpmpppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmpppmp) (by decide +kernel) hp))) (boxRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmpmpppmp : List SignStep := [
   .box (0,3,6) true (4961033/1250000000),
   .box (0,3,7) true (25519307/400000000),
   .box (0,5,8) false (-8122281689/1000000000000),
   .box (0,5,9) true (5441387937/100000000000),
   .box (0,6,8) false (-17754825467/62500000000),
   .box (0,6,9) true (415997757/25000000000),
   .box (0,7,8) false (-176472310063/1000000000000),
   .box (1,3,5) false (-3164156491/250000000000),
   .box (1,4,5) false (-189989491057/1000000000000),
   .box (1,5,6) true (9847554941/500000000000),
   .box (1,6,8) false (1173309137/31250000000),
   .box (2,3,5) true (-91789082231/1000000000000),
   .box (2,4,5) true (-21731/250000),
   .box (2,4,7) true (-28249/500000),
   .box (2,5,6) false (61139434157/1000000000000),
   .box (3,5,6) false (8792819053/100000000000),
   .box (3,5,9) false (-1368919433/15625000000),
   .box (4,5,8) true (-6155877923/40000000000),
   .box (4,6,8) true (59995318011/1000000000000),
   .box (4,7,8) true (-21851139311/250000000000),
   .box (5,6,8) false (9543898129/250000000000),
   .box (5,6,9) true (61444276661/1000000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (19920541179/31250000000) .box,
   .capacity ⟨(1,3,4),[6],7,Bracket.fact (1,3,7) false⟩ true (8883030837/15625000000) .box,
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (286167296367/500000000000) .box,
   .plucker ⟨0,1,4,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmpmpppmp : List SFact := conclusions (initial ++ pathRootpmpmpppmp) traceRootpmpmpppmp

theorem signsRootpmpmpppmp_checked :
    replaySigns inputRootpmpmpppmp (initial ++ pathRootpmpmpppmp) traceRootpmpmpppmp = some tableRootpmpmpppmp := by decide +kernel

theorem signsRootpmpmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppmp) : AllHold (SFact.Holds V) tableRootpmpmpppmp :=
  S.stage_signs hp (inputRootpmpmpppmp_sound S hp) signsRootpmpmpppmp_checked

def seedsRootpmpmpppmp : List (Seed × ℚ) := [
   ]

def ancestorsRootpmpmpppmp : Array Endpoint := #[
   ]

theorem seedsRootpmpmpppmp_checked :
    (seedsRootpmpmpppmp.all (fun (b,v) => b.check inputRootpmpmpppmp tableRootpmpmpppmp ancestorsRootpmpmpppmp v)) = true := by decide +kernel

def stepsRootpmpmpppmp : List AreaStep := [
   ]

def recordsRootpmpmpppmp : Array Endpoint := recordsThrough seedsRootpmpmpppmp stepsRootpmpmpppmp 0

theorem recordsRootpmpmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppmp) : RecordsHold A recordsRootpmpmpppmp := by
  have hsigns := signsRootpmpmpppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmpppmp_sound S hp) records_empty seedsRootpmpmpppmp_checked
  exact hbase

theorem terminalRootpmpmpppmp_checked : triangleConflict inputRootpmpmpppmp tableRootpmpmpppmp (1,4,5) false [6,7] (669598948849/1000000000000) .box = true := by decide +kernel

theorem caseRootpmpmpppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmpmpppmp) : False :=
  S.triangle_conflict (inputRootpmpmpppmp_sound S hp) (signsRootpmpmpppmp_sound S hp) terminalRootpmpmpppmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
