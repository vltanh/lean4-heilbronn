module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmp

/-! Exact signed and affine deductions for rootpmmppmmpm. -/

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

def pathRootpmmppmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) false]

def inputRootpmmppmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(1199/2000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpm) : inputRootpmmppmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpm) (by decide +kernel) hp))) (boxRootpmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmp) (later := pathRootpmmppmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmpm : List SignStep := [
   .box (0,6,9) true (-10706069171/125000000000),
   .box (1,4,5) false (-3087157733/1000000000000),
   .box (2,3,5) true (90221658693/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,5,8),[6],7,Bracket.fact (5,8,7) true⟩ false (525853240557/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,3,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,1,3,5,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,4,5,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,8) false)]

def tableRootpmmppmmpm : List SFact := conclusions (initial ++ pathRootpmmppmmpm) traceRootpmmppmmpm

theorem signsRootpmmppmmpm_checked :
    replaySigns inputRootpmmppmmpm (initial ++ pathRootpmmppmmpm) traceRootpmmppmmpm = some tableRootpmmppmmpm := by decide +kernel

theorem signsRootpmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpm) : AllHold (SFact.Holds V) tableRootpmmppmmpm :=
  S.stage_signs hp (inputRootpmmppmmpm_sound S hp) signsRootpmmppmmpm_checked

def seedsRootpmmppmmpm : List (Seed × ℚ) := [
   (.cost (0,1,6) false [5,7],(347/500)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [6,7],(347/500)),
   (.cost (1,5,8) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 0,(113207/1000000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (2,5,8) false .box,(525853240557/1000000000000))]

def ancestorsRootpmmppmmpm : Array Endpoint := #[
   recordAt recordsGlobalFinal 142]

theorem seedsRootpmmppmmpm_checked :
    (seedsRootpmmppmmpm.all (fun (b,v) => b.check inputRootpmmppmmpm tableRootpmmppmmpm ancestorsRootpmmppmmpm v)) = true := by decide +kernel

theorem ancestorsRootpmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpm) : RecordsHold A ancestorsRootpmmppmmpm := by
  intro i hi
  have h : i < 1 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmpm) (by decide +kernel) hp)) 142

def stepsRootpmmppmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [13,8,2],⟨17,false,(191107/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,8⟩)) [10,4,9,6,16],⟨268,true,(12857/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,6⟩)) [5,2,8,1,19],⟨267,true,(33943/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,5,6⟩)) [20,7,6,12,18],⟨168,true,(177309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 1 2 3 6)) [3,12,9,7,4,11,18],⟨136,true,(14509/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [6,15,14],⟨12,false,(1893/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [21,5,8],⟨126,true,(80443/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,8,false⟩) [16,9,23,25,6,10],⟨268,true,(107377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [17,26,22,25,24,14],⟨16,false,(138719/200000)⟩⟩]

def recordsRootpmmppmmpm : Array Endpoint := recordsThrough seedsRootpmmppmmpm stepsRootpmmppmmpm 9

theorem recordsRootpmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmpm) : RecordsHold A recordsRootpmmppmmpm := by
  have hsigns := signsRootpmmppmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmpm_sound S hp) (ancestorsRootpmmppmmpm_sound S hp) seedsRootpmmppmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmpm stepsRootpmmppmmpm 9) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmmpm.drop 0).take 9) (by decide +kernel)
  exact h0

def endRootpmmppmmpm : ScalarEnd := .interval 0 27

theorem terminalRootpmmppmmpm_checked : endRootpmmppmmpm.check tableRootpmmppmmpm recordsRootpmmppmmpm = true := by decide +kernel

theorem caseRootpmmppmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmmpm) : False :=
  S.scalar_end (signsRootpmmppmmpm_sound S hp) (recordsRootpmmppmmpm_sound S hp) terminalRootpmmppmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
