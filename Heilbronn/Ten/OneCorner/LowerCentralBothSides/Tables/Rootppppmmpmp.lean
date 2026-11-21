module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmpm

/-! Exact signed and affine deductions for rootppppmmpmp. -/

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

def pathRootppppmmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) false,Bracket.fact (3,6,7) true]

def inputRootppppmmpmp : Box := [((793123/1000000),(10997/12500)),((793123/1000000),(879439/1000000)),((708623/1000000),(879759/1000000)),((793123/1000000),(10993/12500)),((22637/200000),(502239/1000000)),((95519/500000),(599997/1000000)),((465711/1000000),(363661/500000)),((286881/1000000),(287631/500000)),((509669/1000000),(19661/25000)),((505761/1000000),(19669/25000)),((9237/10000),1),((105749/1000000),(430217/1000000)),((10571/100000),(90071/500000)),((923739/1000000),1)]

theorem inputRootppppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpmp) : inputRootppppmmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpmp) (by decide +kernel) hp))) (boxRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpmp : List SignStep := [
   .box (0,4,6) false (251233833/6250000000),
   .box (0,5,8) false (39609955263/1000000000000),
   .box (0,5,9) true (3531260859/1000000000000),
   .box (0,6,8) false (23957154587/500000000000),
   .box (0,6,9) true (-13062662649/40000000000),
   .box (0,7,8) false (-6441578911/50000000000),
   .box (0,7,9) true (-329072612471/1000000000000),
   .box (1,3,5) false (-301373609/2000000000),
   .box (1,3,6) false (-156402291/1000000000),
   .box (1,4,5) false (-176588045743/1000000000000),
   .box (1,5,7) true (22409213/488281250),
   .box (2,3,5) true (-122824230529/500000000000),
   .box (2,4,5) true (-72721/250000),
   .box (2,4,6) true (-65801/1000000),
   .box (2,5,7) false (3108784149/100000000000),
   .box (3,5,9) false (-12258390649/62500000000),
   .box (3,6,9) false (-83997241693/500000000000),
   .box (3,7,9) false (2393696477/100000000000),
   .box (4,5,8) true (-217971949903/1000000000000),
   .box (4,6,8) true (-92953305009/1000000000000),
   .box (4,7,8) true (-31652099269/1000000000000),
   .box (5,7,8) false (11411385049/250000000000),
   .box (5,7,9) true (4370237973/125000000000),
   .box (5,8,9) true (5953903813/100000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .capacity ⟨(1,7,9),[],6,Bracket.fact (1,7,6) false⟩ true (53615578321/250000000000) .box,
   .capacity ⟨(2,6,8),[],7,Bracket.fact (6,8,7) true⟩ false (129933342589/500000000000) .box,
   .capacity ⟨(3,4,6),[],5,Bracket.fact (4,6,5) false⟩ true (242928245687/1000000000000) .box,
   .capacity ⟨(3,4,7),[],6,Bracket.fact (4,7,6) false⟩ true (184838657761/1000000000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨3,1,5,6,7⟩ (Bracket.fact (3,5,7) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,0,3) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) false),
   .capacity ⟨(0,2,3),[6,7],5,Bracket.fact (3,0,5) false⟩ true (773694375201/1000000000000) .box,
   .capacity ⟨(3,5,8),[7],6,Bracket.fact (5,8,6) false⟩ true (13728073563/20000000000) .box,
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,0,1,8,9⟩ (Bracket.fact (6,8,9) true)]

def tableRootppppmmpmp : List SFact := conclusions (initial ++ pathRootppppmmpmp) traceRootppppmmpmp

theorem signsRootppppmmpmp_checked :
    replaySigns inputRootppppmmpmp (initial ++ pathRootppppmmpmp) traceRootppppmmpmp = some tableRootppppmmpmp := by decide +kernel

theorem signsRootppppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpmp) : AllHold (SFact.Holds V) tableRootppppmmpmp :=
  S.stage_signs hp (inputRootppppmmpmp_sound S hp) signsRootppppmmpmp_checked

def seedsRootppppmmpmp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(629044093129/1000000000000)),
   (.floor (0,1,3) false,(793123/1000000)),
   (.floor (0,1,6) false,(369366105453/1000000000000)),
   (.cost (0,2,3) true [6,7],(347/500)),
   (.floor (0,2,9) true,(732638646897/1000000000000)),
   (.cost (0,3,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.ancestor ⟨126,true,(533/5000)⟩ 0,(533/5000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 1,(60101/500000)),
   (.cost (2,3,6) true [7],(279/1000)),
   (.ancestor ⟨237,true,(126889/1000000)⟩ 2,(126889/1000000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cap (0,1,7) false .box,(216212017/312500000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,3,9) true .box,(92509146267/100000000000)),
   (.cap (1,2,3) true .box,(879759206877/1000000000000)),
   (.cap (2,3,9) true .box,(811634773467/1000000000000))]

def ancestorsRootppppmmpmp : Array Endpoint := #[
   recordAt recordsRootppppmmpm 111,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppppmmpm 73]

theorem seedsRootppppmmpmp_checked :
    (seedsRootppppmmpmp.all (fun (b,v) => b.check inputRootppppmmpmp tableRootppppmmpmp ancestorsRootppppmmpmp v)) = true := by decide +kernel

theorem ancestorsRootppppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpmp) : RecordsHold A ancestorsRootppppmmpmp := by
  intro i hi
  have h : i < 3 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmp) (by decide +kernel) hp)) 111
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpmp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmp) (by decide +kernel) hp)) 73

def stepsRootppppmmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 7)) [15,10,5],⟨27,false,(276903/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [19,11,6],⟨26,false,(183903/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [17,9,7],⟨136,false,(6177/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,6) 7)) [10,11,13],⟨236,true,(312889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [5,2,1,6,14],⟨36,true,(156257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [22,0,7,3,20],⟨123,true,(736261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [22,4,12,3,20],⟨239,true,(399363/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [18,20,22,4,12],⟨23,false,(14901/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [22,1,24,23,21],⟨23,true,(146999/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [21,26,22,1,23],⟨123,false,(768059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [25,1,8,27,16],⟨123,true,(156057/200000)⟩⟩]

def recordsRootppppmmpmp : Array Endpoint := recordsThrough seedsRootppppmmpmp stepsRootppppmmpmp 11

theorem recordsRootppppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpmp) : RecordsHold A recordsRootppppmmpmp := by
  have hsigns := signsRootppppmmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpmp_sound S hp) (ancestorsRootppppmmpmp_sound S hp) seedsRootppppmmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpmp stepsRootppppmmpmp 11) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmpmp.drop 0).take 11) (by decide +kernel)
  exact h0

def endRootppppmmpmp : ScalarEnd := .interval 29 28

theorem terminalRootppppmmpmp_checked : endRootppppmmpmp.check tableRootppppmmpmp recordsRootppppmmpmp = true := by decide +kernel

theorem caseRootppppmmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmpmp) : False :=
  S.scalar_end (signsRootppppmmpmp_sound S hp) (recordsRootppppmmpmp_sound S hp) terminalRootppppmmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
