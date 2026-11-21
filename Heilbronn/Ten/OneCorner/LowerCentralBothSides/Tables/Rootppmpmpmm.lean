module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpm

/-! Exact signed and affine deductions for rootppmpmpmm. -/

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
set_option Elab.async false

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

def pathRootppmpmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) true,Bracket.fact (4,5,7) false,Bracket.fact (2,6,7) false]

def inputRootppmpmpmm : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(292323/500000)),((318439/1000000),(171459/200000)),((230007/1000000),(84319/125000)),((215691/1000000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

theorem inputRootppmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmm) : inputRootppmpmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmm) (by decide +kernel) hp))) (boxRootppmpmpm_sound S (scope_sound (earlier := pathRootppmpmpm) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmpmm : List SignStep := [
   .box (0,3,7) true (-11915093483/500000000000),
   .box (0,6,9) true (7921359163/200000000000),
   .box (0,7,8) false (1506385513/62500000000),
   .box (1,3,5) false (42415499/500000000),
   .box (1,4,5) false (-38661571359/500000000000),
   .box (2,3,5) true (26092615207/500000000000),
   .box (3,5,9) false (4135008113/1000000000000),
   .box (4,5,8) true (4643621589/100000000000),
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (11638597/20000000) .box,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (318692922257/500000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨6,1,2,4,7⟩ (Bracket.fact (6,2,4) true)]

def tableRootppmpmpmm : List SFact := conclusions (initial ++ pathRootppmpmpmm) traceRootppmpmpmm

theorem signsRootppmpmpmm_checked :
    replaySigns inputRootppmpmpmm (initial ++ pathRootppmpmpmm) traceRootppmpmpmm = some tableRootppmpmpmm := by decide +kernel

theorem signsRootppmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmm) : AllHold (SFact.Holds V) tableRootppmpmpmm :=
  S.stage_signs hp (inputRootppmpmpmm_sound S hp) signsRootppmpmpmm_checked

def seedsRootppmpmpmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(36302099/125000000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.floor (0,1,4) false,(142293249/500000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.floor (0,1,8) false,(123616321/250000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.floor (0,2,6) true,(24062642319/250000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.floor (0,3,4) true,(7000070703/20000000000)),
   (.ancestor ⟨35,true,(27887/250000)⟩ 2,(27887/250000)),
   (.ancestor ⟨36,true,(27887/250000)⟩ 3,(27887/250000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(8361403/20000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(23267/250000)⟩ 4,(23267/250000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 5,(121583/1000000)),
   (.floor (2,3,4) true,(5723/40000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,5) true [6],(279/1000)),
   (.cost (2,4,7) true [],(93/1000)),
   (.cost (2,4,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [6],(279/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,6,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(30031073733/40000000000)),
   (.cap (0,1,3) false .box,(876129/1000000)),
   (.cap (0,1,4) false .box,(30031073733/40000000000)),
   (.cap (0,1,7) false .box,(618807284313/1000000000000)),
   (.cap (0,2,4) true .box,(34277/40000)),
   (.cap (0,2,7) true .box,(2956768297/4000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,4,9) true .box,(750779/1000000)),
   (.cap (0,8,9) true .box,(494240146529/500000000000)),
   (.cap (1,2,4) true .box,(34277/40000)),
   (.cap (1,2,7) true .box,(2538624969/4000000000)),
   (.cap (1,3,4) true .box,(11638597/20000000)),
   (.cap (1,4,9) true .box,(114869187/500000000)),
   (.cap (2,3,9) true .box,(204608777021/250000000000)),
   (.cap (2,4,9) true .box,(750779/1000000)),
   (.cap (2,7,9) true .box,(27862054021/50000000000)),
   (.cap (3,4,9) true .box,(19772781867/40000000000)),
   (.cap (3,5,9) false .box,(189712913741/250000000000)),
   (.cap (4,5,9) false .box,(318692922257/500000000000))]

def ancestorsRootppmpmpmm : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppmpmpm 55,
   recordAt recordsRootppmpmpm 56,
   recordAt recordsRootppmpmpm 52,
   recordAt recordsGlobalFinal 134]

theorem seedsRootppmpmpmm_checked :
    (seedsRootppmpmpmm.all (fun (b,v) => b.check inputRootppmpmpmm tableRootppmpmpmm ancestorsRootppmpmpmm v)) = true := by decide +kernel

theorem ancestorsRootppmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmm) : RecordsHold A ancestorsRootppmpmpmm := by
  intro i hi
  have h : i < 6 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppmpmpm_sound S (scope_sound (earlier := pathRootppmpmpm) (later := pathRootppmpmpmm) (by decide +kernel) hp)) 55
  · exact S.area_record (recordsRootppmpmpm_sound S (scope_sound (earlier := pathRootppmpmpm) (later := pathRootppmpmpmm) (by decide +kernel) hp)) 56
  · exact S.area_record (recordsRootppmpmpm_sound S (scope_sound (earlier := pathRootppmpmpm) (later := pathRootppmpmpmm) (by decide +kernel) hp)) 52
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmm) (by decide +kernel) hp)) 134

def stepsRootppmpmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [62,14,3],⟨135,false,(671581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [62,23,15],⟨16,false,(671581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [41,10,17],⟨27,true,(1129/4000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [41,21,30],⟨127,true,(69767/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [75,43,54],⟨246,false,(378779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [75,44,56],⟨247,false,(378779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [15,3,1,16,81],⟨35,true,(111551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [19,6,27,0,63],⟨129,true,(121941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [41,12,43,82,76],⟨26,true,(109667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [37,21,41,19,71],⟨246,true,(115333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [89,87,43,19,75],⟨126,true,(104699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,8,9⟩)) [34,45,35,38,74],⟨248,true,(127633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [37,43,38,41,76],⟨246,true,(26269/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [49,1,23,86,80],⟨36,true,(1743/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [38,2,27,8,70],⟨49,true,(137947/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,5,7,9⟩)) [38,52,36,56,79],⟨247,true,(8873/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,4,7⟩)) [41,25,53,90,84],⟨167,true,(94207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,4,5⟩)) [40,26,52,83,85],⟨157,true,(6851/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [45,5,33,11,69],⟨128,true,(75501/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [38,6,27,12,68],⟨129,true,(132401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,4,6⟩)) [43,94,54,12,75],⟨69,true,(173479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 2 3 4 9)) [34,60,48,42,38,50,74],⟨468,true,(21137/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [86,62,3],⟨135,false,(335789/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [23,93,62],⟨16,false,(671577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [95,70,26],⟨127,false,(621957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [52,26,97],⟨145,true,(16151/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [53,26,96],⟨146,true,(280207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [92,39,51],⟨245,true,(63469/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [95,75,56],⟨279,false,(515811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,101,58],⟨458,true,(58337/200000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [40,108],⟨259,true,(34581/250000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [54,77],⟨369,true,(28837/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [19],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [61,20,9,3,65,70],⟨245,false,(750777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [61,20,9,3,100,31,43],⟨569,true,(102969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,4,false⟩) [62,23,93,4,63,72],⟨146,false,(601417/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,8,false⟩) [62,23,93,4,11,98,35],⟨268,true,(20077/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,3,false⟩) [103,28,16,3,1,93],⟨35,true,(1743/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [103,28,16,3,61,90],⟨125,false,(528343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [103,28,16,3,63,115],⟨145,false,(313063/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [103,28,16,3,11,98,116],⟨258,true,(51027/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,3,4,false⟩) [66,41,17,88,13,34,46],⟨346,true,(65817/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [104,41,96,90,61,64],⟨16,false,(6163/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [102,49,28,23,72,119],⟨146,false,(5333/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [119,52,97,26,70,20],⟨127,false,(11771/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [119,52,97,26,19,107],⟨247,true,(150217/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [119,52,97,26,118,113],⟨257,false,(37889/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [119,52,97,26,99,75,110],⟨279,false,(243769/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [123,53,96,26,63,122],⟨17,false,(298201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,2,false⟩) [75,54,43,92,19,99],⟨126,true,(109129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,54,43,92,20,105,29],⟨156,true,(30373/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,56,44,125,20,105,29],⟨157,true,(89239/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,4,9,true⟩) [75,56,44,125,75],⟨479,false,(160781/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,4,8,true⟩) [126,57,41,39,91,109,55],⟨468,true,(16099/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [127,59,43,41,125,38],⟨246,true,(80519/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,4,9,true⟩) [127,59,43,41,75,132],⟨469,false,(52569/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [78,114,111,49,72,119,27],⟨146,false,(265999/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,114,111,49,35,120,45],⟨268,true,(23503/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [135,59,56,53,134,38],⟨247,true,(30253/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [62,117,3],⟨135,false,(671577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [122,130,16],⟨15,false,(25113/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [41,129,96],⟨127,true,(18521/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,131],⟨145,true,(182239/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [137,43,60],⟨289,true,(60703/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [121,49,51],⟨345,true,(158817/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,133,58],⟨458,true,(39349/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [93,3,1,16,122],⟨35,true,(60779/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [134,99,43,19,75],⟨126,true,(57183/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,8,9⟩)) [34,143,35,38,74],⟨248,true,(131919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [138,43,38,41,127],⟨246,true,(161237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [49,1,23,146,139],⟨36,true,(56469/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [148,22,47,19,112],⟨148,true,(207/625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,151,145,26,119],⟨478,true,(1919/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,4,7⟩)) [41,106,53,147,84],⟨167,true,(96877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [143,5,33,11,69],⟨128,true,(32653/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,141,148,24,35,26,112],⟨178,true,(7921/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,130,62],⟨256,true,(97083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [38,130,27,156,99,51,70],⟨569,true,(61649/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [47,156,148,49,35,51,112],⟨568,true,(97863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [146,62,3],⟨135,false,(661571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [152,26,155],⟨148,true,(34737/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [149,156,51],⟨245,true,(8783/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [75,149,43],⟨469,false,(248271/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [156,41,57],⟨257,true,(283083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,133,158],⟨458,true,(63931/200000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [163,127],⟨259,true,(37043/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,3,false⟩) [122,130,16,3,1,150],⟨35,true,(121767/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [122,130,16,3,61,147],⟨125,false,(253467/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [122,130,16,3,63,136],⟨145,false,(604471/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [122,130,16,3,11,154,137],⟨258,true,(53651/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [124,41,153,147,61,128],⟨16,false,(120429/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [124,41,153,147,160,148,152],⟨468,true,(70799/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [159,49,130,23,1,166],⟨36,true,(28669/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [168,52,131,26,63,140],⟨17,false,(290789/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [168,52,131,26,70,20],⟨127,false,(115787/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [168,52,131,26,19,161],⟨247,true,(80413/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [168,52,131,26,167,113],⟨257,false,(74719/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [168,52,131,26,99,75,165],⟨279,false,(29787/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [168,52,131,26,160,164],⟨478,true,(3207/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,2,false⟩) [75,54,43,149,19,99],⟨126,true,(114401/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,54,43,149,20,142,29],⟨156,true,(31657/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,56,44,175,20,142,29],⟨157,true,(38777/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [176,57,41,156,34,144,46],⟨346,true,(6787/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [177,59,43,41,175,38],⟨246,true,(83403/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [78,157,111,49,72,168,27],⟨146,false,(515331/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,157,111,49,35,169,143],⟨268,true,(30379/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [162,59,56,53,183,38],⟨247,true,(20153/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [62,166,3],⟨135,false,(330681/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [170,180,16],⟨15,false,(382517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [41,179,153],⟨127,true,(152139/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,181],⟨145,true,(75977/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [178,26,155],⟨148,true,(88511/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [75,183,43],⟨469,false,(490973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [185,43,60],⟨289,true,(76879/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [182,49,51],⟨345,true,(16087/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,171,158],⟨458,true,(332461/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [172,3,1,16,170],⟨35,true,(62449/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [183,99,43,19,75],⟨126,true,(115383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,8,9⟩)) [34,193,35,38,74],⟨248,true,(66309/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [186,43,38,41,177],⟨246,true,(41721/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [49,1,23,196,187],⟨36,true,(7197/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,191,195,26,168],⟨478,true,(105621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [38,53,199,56,192],⟨247,true,(40767/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [193,5,33,11,69],⟨128,true,(165267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,189,198,24,35,26,112],⟨178,true,(80523/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [197,52,41,190,189,51,113],⟨167,true,(99041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,180,62],⟨256,true,(12251/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [38,180,27,206,99,51,70],⟨569,true,(63779/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [47,206,198,49,35,51,112],⟨568,true,(24589/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [196,62,3],⟨135,false,(658231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,197,205],⟨127,true,(9607/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [201,26,204],⟨148,true,(359667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [199,206,51],⟨245,true,(89473/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [206,41,57],⟨257,true,(35501/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,171,208],⟨458,true,(166477/500000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [213,177],⟨259,true,(30339/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,3,false⟩) [170,180,16,3,1,200],⟨35,true,(124971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [170,180,16,3,61,197],⟨125,false,(100209/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [170,180,16,3,63,184],⟨145,false,(598457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [170,180,16,3,11,203,185],⟨258,true,(21713/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,4,9,false⟩) [70,202,26,210,27,38],⟨479,true,(18603/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [174,41,205,197,61,173],⟨16,false,(596451/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [174,41,205,197,211,198,201],⟨468,true,(151049/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [209,49,180,23,1,216],⟨36,true,(11571/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [209,49,180,23,72,218],⟨146,false,(510723/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [218,52,181,26,63,188],⟨17,false,(576879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [218,52,181,26,70,20],⟨127,false,(288071/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [218,52,181,26,19,212],⟨247,true,(163463/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [218,52,181,26,217,113],⟨257,false,(595299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [218,52,181,26,99,75,215],⟨279,false,(47329/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [218,52,181,26,22,194],⟨347,true,(46677/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [218,52,181,26,211,214],⟨478,true,(107633/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,2,false⟩) [75,54,43,199,19,99],⟨126,true,(28849/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,54,43,199,20,190,29],⟨156,true,(16067/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,220,44,227,20,190,29],⟨157,true,(19961/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [228,57,41,206,34,194,230],⟨346,true,(171/1250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [229,59,43,41,227,38],⟨246,true,(21061/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,207,111,49,35,219,193],⟨268,true,(122247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [62,216,3],⟨135,false,(329079/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [221,233,16],⟨15,false,(74983/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [41,232,205],⟨127,true,(307437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [230,24,26],⟨134,true,(139677/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,234],⟨145,true,(38561/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [231,26,204],⟨148,true,(361679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [236,206,51],⟨245,true,(44937/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [75,236,43],⟨469,false,(489291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [237,43,60],⟨289,true,(308247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [235,49,51],⟨345,true,(807/2500)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,222,208],⟨458,true,(68481/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [223,3,1,16,221],⟨35,true,(126251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [236,99,43,19,75],⟨126,true,(115679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,8,9⟩)) [34,246,35,38,74],⟨248,true,(66373/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [49,1,23,249,238],⟨36,true,(1811/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [244,26,52,19,218],⟨247,true,(2558/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,7,9⟩)) [253,27,38,26,70],⟨479,true,(18617/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [247,26,52,241,218],⟨347,true,(46787/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,243,248,26,218],⟨478,true,(54707/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [38,53,236,254,245],⟨247,true,(163963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [246,5,33,11,69],⟨128,true,(2588/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,240,251,24,35,26,112],⟨178,true,(32409/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [250,52,41,242,240,51,113],⟨167,true,(50089/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,233,62],⟨256,true,(6147/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [38,233,27,261,99,51,70],⟨569,true,(6457/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [47,261,251,49,35,51,112],⟨568,true,(197/2000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [249,62,3],⟨135,false,(328439/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,250,260],⟨127,true,(308857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [255,24,26],⟨134,true,(139787/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [256,26,259],⟨148,true,(364459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [236,261,51],⟨245,true,(2249/6250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [261,41,57],⟨257,true,(4443/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,222,263],⟨458,true,(342549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [254,53,59],⟨469,true,(55817/200000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [269,229],⟨259,true,(38199/250000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [271,77],⟨369,true,(144229/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,3,false⟩) [221,233,16,3,1,252],⟨35,true,(63141/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [221,233,16,3,61,250],⟨125,false,(99723/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [221,233,16,3,63,224],⟨145,false,(119257/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [221,233,16,3,11,258,237],⟨258,true,(21777/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,4,9,false⟩) [70,257,26,265,27,38],⟨479,true,(11639/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [226,41,260,250,61,225],⟨16,false,(37167/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [226,41,260,250,267,251,256],⟨468,true,(154639/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [264,49,233,23,1,274],⟨36,true,(58067/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [264,49,233,23,72,276],⟨146,false,(101811/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [276,52,234,26,63,239],⟨17,false,(28753/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [276,52,234,26,70,20],⟨127,false,(575119/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [276,52,234,26,19,268],⟨247,true,(82181/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [276,52,234,26,275,113],⟨257,false,(594353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [276,52,234,26,99,75,272],⟨279,false,(472107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [276,52,234,26,266,247],⟨347,true,(93949/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [276,52,234,26,267,270],⟨478,true,(27567/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,271,43,236,20,242,29],⟨156,true,(25849/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,278,44,285,20,242,29],⟨157,true,(201737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [286,57,41,261,34,247,288],⟨346,true,(34361/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [287,59,43,41,285,38],⟨246,true,(2642/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,262,273,49,35,277,246],⟨268,true,(61199/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [62,274,3],⟨135,false,(656847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [279,290,16],⟨15,false,(372427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [288,24,26],⟨134,true,(279949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,291],⟨145,true,(387737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [289,26,259],⟨148,true,(365313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [293,261,51],⟨245,true,(9011/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [294,43,60],⟨289,true,(154199/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [292,49,51],⟨345,true,(80861/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,280,263],⟨458,true,(346139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [281,3,1,16,279],⟨35,true,(25339/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [293,99,43,19,75],⟨126,true,(23157/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,8,9⟩)) [34,301,35,38,74],⟨248,true,(33193/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [49,1,23,304,295],⟨36,true,(58099/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [300,26,52,19,276],⟨247,true,(20557/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,7,9⟩)) [308,27,38,26,70],⟨479,true,(46583/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [302,26,52,297,276],⟨347,true,(23527/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,299,303,26,276],⟨478,true,(55481/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [301,5,33,11,69],⟨128,true,(41427/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,265,306,24,35,26,112],⟨178,true,(32497/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [305,52,41,298,265,51,113],⟨167,true,(10063/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,290,62],⟨256,true,(1231/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [38,290,27,315,99,51,70],⟨569,true,(2027/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [47,315,306,49,35,51,112],⟨568,true,(98547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [304,62,3],⟨135,false,(328217/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,305,314],⟨127,true,(61883/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [310,24,26],⟨134,true,(70027/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [311,26,313],⟨148,true,(366447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [293,315,51],⟨245,true,(45071/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [315,41,57],⟨257,true,(889/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,280,317],⟨458,true,(173093/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [309,53,59],⟨469,true,(139583/500000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [323,287],⟨259,true,(76597/500000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [325,77],⟨369,true,(144271/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,3,false⟩) [279,290,16,3,1,307],⟨35,true,(25341/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [279,290,16,3,61,305],⟨125,false,(124461/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [279,290,16,3,63,282],⟨145,false,(297781/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [279,290,16,3,11,312,294],⟨258,true,(13621/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [284,41,314,305,61,283],⟨16,false,(593997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [284,41,314,305,321,306,311],⟨468,true,(156091/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [318,49,290,23,1,328],⟨36,true,(116273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [318,49,290,23,72,330],⟨146,false,(254251/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [330,52,291,26,63,296],⟨17,false,(574459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [330,52,291,26,70,20],⟨127,false,(574777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [330,52,291,26,19,322],⟨247,true,(41169/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [330,52,291,26,329,113],⟨257,false,(594043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [330,52,291,26,99,75,326],⟨279,false,(471707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [330,52,291,26,320,302],⟨347,true,(94247/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [330,52,291,26,321,324],⟨478,true,(111281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,325,43,293,20,298,29],⟨156,true,(129509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,309,44,338,20,298,29],⟨157,true,(6329/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [339,57,41,315,34,302,341],⟨346,true,(137773/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [340,59,43,41,338,38],⟨246,true,(169293/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,316,327,49,35,331,301],⟨268,true,(122433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [62,328,3],⟨135,false,(82053/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [332,343,16],⟨15,false,(11609/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [341,24,26],⟨134,true,(280247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,344],⟨145,true,(24283/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [342,26,313],⟨148,true,(183383/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [346,315,51],⟨245,true,(360773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [347,43,60],⟨289,true,(308433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [345,49,51],⟨345,true,(323773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,333,317],⟨458,true,(173819/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [334,3,1,16,332],⟨35,true,(126861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [346,99,43,19,75],⟨126,true,(115821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,8,9⟩)) [34,354,35,38,74],⟨248,true,(132779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [49,1,23,357,348],⟨36,true,(14537/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [353,26,52,19,330],⟨247,true,(41177/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,7,9⟩)) [361,27,38,26,70],⟨479,true,(93193/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [355,26,52,350,330],⟨347,true,(1179/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,352,356,26,330],⟨478,true,(111557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [354,5,33,11,69],⟨128,true,(6629/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,319,359,24,35,26,112],⟨178,true,(162657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [358,52,41,351,319,51,113],⟨167,true,(50401/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,343,62],⟨256,true,(98527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [38,343,27,368,99,51,70],⟨569,true,(129947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [47,368,359,49,35,51,112],⟨568,true,(98563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [357,62,3],⟨135,false,(164067/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,358,367],⟨127,true,(309623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [363,24,26],⟨134,true,(876/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [364,26,366],⟨148,true,(183607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [346,368,51],⟨245,true,(18041/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [368,41,57],⟨257,true,(284527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,333,370],⟨458,true,(173827/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [362,53,59],⟨469,true,(279193/1000000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [376,340],⟨259,true,(153331/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [378,77],⟨369,true,(28857/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,3,false⟩) [332,343,16,3,1,360],⟨35,true,(25373/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [332,343,16,3,61,358],⟨125,false,(497551/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [332,343,16,3,63,335],⟨145,false,(595299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [332,343,16,3,11,365,347],⟨258,true,(54497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [337,41,367,358,61,336],⟨16,false,(593771/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [337,41,367,358,374,359,364],⟨468,true,(39161/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [371,49,343,23,1,381],⟨36,true,(4653/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [371,49,343,23,72,383],⟨146,false,(508301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [383,52,344,26,63,349],⟨17,false,(287117/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [383,52,344,26,70,20],⟨127,false,(143663/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [383,52,344,26,19,375],⟨247,true,(41197/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [383,52,344,26,382,113],⟨257,false,(74241/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [383,52,344,26,99,75,379],⟨279,false,(235781/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [383,52,344,26,373,355],⟨347,true,(94373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [383,52,344,26,374,377],⟨478,true,(111679/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,378,43,346,20,351,29],⟨156,true,(129607/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,362,44,391,20,351,29],⟨157,true,(101411/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [392,57,41,368,34,355,394],⟨346,true,(137919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [393,59,43,41,391,38],⟨246,true,(169367/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,369,380,49,35,384,354],⟨268,true,(122443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [62,381,3],⟨135,false,(82033/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [385,396,16],⟨15,false,(92791/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [394,24,26],⟨134,true,(280373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,397],⟨145,true,(194411/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [395,26,366],⟨148,true,(45917/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [399,368,51],⟨245,true,(180447/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [400,43,60],⟨289,true,(308443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [398,49,51],⟨345,true,(323919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,386,370],⟨458,true,(348207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [387,3,1,16,385],⟨35,true,(126917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [399,99,43,19,75],⟨126,true,(57917/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,8,9⟩)) [34,407,35,38,74],⟨248,true,(6639/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [49,1,23,410,401],⟨36,true,(116333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [406,26,52,19,383],⟨247,true,(164799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,7,9⟩)) [414,27,38,26,70],⟨479,true,(93203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [408,26,52,403,383],⟨347,true,(23601/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,405,409,26,383],⟨478,true,(22357/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [407,5,33,11,69],⟨128,true,(16573/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,372,412,24,35,26,112],⟨178,true,(1017/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [411,52,41,404,372,51,113],⟨167,true,(50433/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,396,62],⟨256,true,(19709/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [38,396,27,421,99,51,70],⟨569,true,(130029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [47,421,412,49,35,51,112],⟨568,true,(98569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [410,62,3],⟨135,false,(164053/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,411,420],⟨127,true,(3097/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [416,24,26],⟨134,true,(70101/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [417,26,419],⟨148,true,(73501/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [399,421,51],⟨245,true,(22557/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [421,41,57],⟨257,true,(56909/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,386,423],⟨458,true,(348213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [415,53,59],⟨469,true,(279203/1000000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [429,393],⟨259,true,(153381/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [431,77],⟨369,true,(14429/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,3,false⟩) [385,396,16,3,1,413],⟨35,true,(126919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [385,396,16,3,61,411],⟨125,false,(124363/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [385,396,16,3,63,388],⟨145,false,(74401/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [385,396,16,3,11,418,400],⟨258,true,(54501/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [390,41,420,411,61,389],⟨16,false,(74211/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [390,41,420,411,427,412,417],⟨468,true,(31371/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [424,49,396,23,1,434],⟨36,true,(58171/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [424,49,396,23,72,436],⟨146,false,(63529/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [436,52,397,26,63,402],⟨17,false,(143539/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [436,52,397,26,70,20],⟨127,false,(574609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [436,52,397,26,19,428],⟨247,true,(164827/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [436,52,397,26,435,113],⟨257,false,(593889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [436,52,397,26,99,75,432],⟨279,false,(471511/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [436,52,397,26,426,408],⟨347,true,(11803/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [436,52,397,26,427,430],⟨478,true,(111829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,431,43,399,20,404,29],⟨156,true,(129643/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,415,44,444,20,404,29],⟨157,true,(202931/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [445,57,41,421,34,408,447],⟨346,true,(6899/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [446,59,43,41,444,38],⟨246,true,(169393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,422,433,49,35,437,407],⟨268,true,(24489/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [438,449,16],⟨15,false,(74209/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [447,24,26],⟨134,true,(35053/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,450],⟨145,true,(388931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [448,26,419],⟨148,true,(367549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [452,421,51],⟨245,true,(180469/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [453,43,60],⟨289,true,(61689/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [451,49,51],⟨345,true,(16199/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,439,423],⟨458,true,(43553/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [440,3,1,16,438],⟨35,true,(63469/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [452,99,43,19,75],⟨126,true,(115839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,8,9⟩)) [34,459,35,38,74],⟨248,true,(132781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [458,26,52,19,436],⟨247,true,(164831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,7,9⟩)) [465,27,38,26,70],⟨479,true,(46603/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [460,26,52,455,436],⟨347,true,(23609/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,457,461,26,436],⟨478,true,(111869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [459,5,33,11,69],⟨128,true,(165731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,425,464,24,35,26,112],⟨178,true,(20343/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [463,52,41,456,425,51,113],⟨167,true,(100889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,449,62],⟨256,true,(98551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [38,449,27,472,99,51,70],⟨569,true,(65029/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [47,472,464,49,35,51,112],⟨568,true,(98571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [462,62,3],⟨135,false,(656191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,463,471],⟨127,true,(9679/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [467,24,26],⟨134,true,(70109/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [468,26,470],⟨148,true,(367613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [452,472,51],⟨245,true,(22559/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [472,41,57],⟨257,true,(284551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,439,474],⟨458,true,(174213/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [466,53,59],⟨469,true,(139603/500000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [480,446],⟨259,true,(76699/500000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [482,77],⟨369,true,(36073/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [438,449,16,3,61,463],⟨125,false,(62177/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [438,449,16,3,63,441],⟨145,false,(74397/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [438,449,16,3,11,469,453],⟨258,true,(21801/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [443,41,471,463,61,442],⟨16,false,(593659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [443,41,471,463,478,464,468],⟨468,true,(39233/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [475,49,449,23,1,462],⟨36,true,(116349/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [475,49,449,23,72,486],⟨146,false,(508207/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [486,52,450,26,63,454],⟨17,false,(35883/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [486,52,450,26,70,20],⟨127,false,(287297/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [486,52,450,26,19,479],⟨247,true,(164841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [486,52,450,26,485,113],⟨257,false,(4751/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [486,52,450,26,99,75,483],⟨279,false,(235747/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [486,52,450,26,477,460],⟨347,true,(94443/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [486,52,450,26,478,481],⟨478,true,(22377/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,482,43,452,20,456,29],⟨156,true,(129657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,3,4,true⟩) [75,482,43,452,112,77],⟨346,false,(181527/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,466,44,494,20,456,29],⟨157,true,(50743/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [495,57,41,472,34,460,497],⟨346,true,(138003/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [496,59,43,41,494,38],⟨246,true,(84701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,473,484,49,35,487,459],⟨268,true,(61223/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [488,499,16],⟨15,false,(185501/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [497,24,26],⟨134,true,(280443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,501],⟨145,true,(97243/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [498,26,470],⟨148,true,(367629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [503,472,51],⟨245,true,(360953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [504,43,60],⟨289,true,(154223/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [502,49,51],⟨345,true,(324003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,489,474],⟨458,true,(348503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [490,3,1,16,488],⟨35,true,(25389/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [503,99,43,19,75],⟨126,true,(115841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [509,26,52,19,486],⟨247,true,(164843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,7,9⟩)) [515,27,38,26,70],⟨479,true,(11651/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [511,26,52,506,486],⟨347,true,(5903/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,508,512,26,486],⟨478,true,(1119/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [510,5,33,11,69],⟨128,true,(41433/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,476,464,24,35,26,112],⟨178,true,(2543/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [514,52,41,507,476,51,113],⟨167,true,(50449/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,499,62],⟨256,true,(49277/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [38,499,27,522,99,51,70],⟨569,true,(13007/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 2 3 4 8)) [47,522,464,49,35,51,112],⟨568,true,(24643/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [513,62,3],⟨135,false,(82023/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,514,521],⟨127,true,(309739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [517,24,26],⟨134,true,(4382/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [518,26,520],⟨148,true,(91913/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [503,522,51],⟨245,true,(90239/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [522,41,57],⟨257,true,(142277/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [51,489,524],⟨458,true,(43563/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [516,53,59],⟨469,true,(34901/125000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [530,496],⟨259,true,(38351/250000)⟩⟩,
   ⟨.support (.pentagon (6,2,8,3,4) true) [503,500],⟨236,true,(54641/500000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [532,77],⟨369,true,(144293/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [488,499,16,3,61,514],⟨125,false,(497403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [488,499,16,3,63,491],⟨145,false,(148791/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [488,499,16,3,7,18,534],⟨235,true,(168247/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [488,499,16,3,11,519,504],⟨258,true,(54503/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [493,41,521,514,61,492],⟨16,false,(37103/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [493,41,521,514,528,464,518],⟨468,true,(156961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [525,49,499,23,1,513],⟨36,true,(116351/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [525,49,499,23,72,537],⟨146,false,(254099/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [537,52,501,26,63,505],⟨17,false,(287059/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [537,52,501,26,70,20],⟨127,false,(143647/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [537,52,501,26,19,529],⟨247,true,(82423/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [537,52,501,26,536,113],⟨257,false,(593869/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [537,52,501,26,99,75,533],⟨279,false,(471487/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [537,52,501,26,527,511],⟨347,true,(94451/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [537,52,501,26,528,531],⟨478,true,(55953/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,532,43,503,20,507,29],⟨156,true,(64831/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,516,44,546,20,507,29],⟨157,true,(202987/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [547,57,41,522,34,511,549],⟨346,true,(138013/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [548,59,43,41,546,38],⟨246,true,(33881/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [78,523,535,49,35,539,510],⟨268,true,(122447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [540,551,16],⟨15,false,(185493/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [549,24,26],⟨134,true,(280451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,552],⟨145,true,(388987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [550,26,520],⟨148,true,(183829/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [555,43,60],⟨289,true,(308447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [553,49,51],⟨345,true,(324013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,541,524],⟨458,true,(348533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [542,3,1,16,540],⟨35,true,(31737/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [35,557,47,18,112],⟨138,true,(42459/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,5,8⟩)) [35,561,538,47,112],⟨358,true,(18701/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,7⟩)) [561,26,52,557,537],⟨347,true,(94453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,559,562,26,537],⟨478,true,(111911/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,526,464,24,35,26,112],⟨178,true,(40689/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [514,52,41,558,526,51,113],⟨167,true,(100901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 2 3)) [0,49,18,16,7,551,62],⟨256,true,(19711/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [563,62,3],⟨135,false,(656181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,514,569],⟨127,true,(154871/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [566,24,26],⟨134,true,(280453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [567,26,568],⟨148,true,(367667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [554,570,51],⟨245,true,(1128/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [570,41,57],⟨257,true,(56911/200000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [576,548],⟨259,true,(153407/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [540,551,16,3,61,514],⟨125,false,(497399/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [540,551,16,3,63,543],⟨145,false,(14879/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [545,41,569,514,61,544],⟨16,false,(118729/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [545,41,569,514,574,464,567],⟨468,true,(156971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,3,false⟩) [571,49,551,23,1,563],⟨36,true,(1818/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,4,false⟩) [571,49,551,23,72,579],⟨146,false,(101639/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [579,52,552,26,63,556],⟨17,false,(287057/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [579,52,552,26,70,20],⟨127,false,(287293/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [579,52,552,26,19,575],⟨247,true,(10303/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [579,52,552,26,578,113],⟨257,false,(148467/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [579,52,552,26,99,75,577],⟨279,false,(94297/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [579,52,552,26,573,561],⟨347,true,(47227/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [579,52,552,26,564,47,565],⟨378,true,(60243/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [579,52,552,26,574,562],⟨478,true,(111913/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,532,43,554,20,558,29],⟨156,true,(2026/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,516,44,586,20,558,29],⟨157,true,(12687/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [587,57,41,570,34,561,589],⟨346,true,(138017/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [588,59,43,41,586,38],⟨246,true,(169407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [589,24,26],⟨134,true,(140227/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,593],⟨145,true,(6078/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [591,26,568],⟨148,true,(367669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [595,570,51],⟨245,true,(180481/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [594,49,51],⟨345,true,(324017/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,581,524],⟨458,true,(348543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [582,3,1,16,580],⟨35,true,(126949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [35,596,47,18,112],⟨138,true,(26537/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [38,596,112,73,70],⟨349,true,(72547/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [52,598,601,26,579],⟨478,true,(22383/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [464,604,38,47,112],⟨489,true,(273881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [514,52,41,597,572,51,113],⟨167,true,(50451/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,514,607],⟨127,true,(309743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [605,26,568],⟨148,true,(367671/1000000)⟩⟩,
   ⟨.support (.pentagon (6,2,8,3,4) true) [595,500],⟨236,true,(21857/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [580,592,16,3,61,514],⟨125,false,(497397/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [580,592,16,3,63,583],⟨145,false,(297579/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [585,41,607,514,61,584],⟨16,false,(593643/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [585,41,607,514,603,35,590],⟨368,true,(2357/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,4,8,true⟩) [585,41,607,514,609,464,605],⟨468,true,(78487/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [612,52,593,26,19,599],⟨247,true,(164849/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,5,false⟩) [612,52,593,26,611,113],⟨257,false,(593867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,4,false⟩) [612,52,593,26,596,600],⟨347,true,(18891/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [612,52,593,26,609,601],⟨478,true,(27979/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,516,44,616,20,597,29],⟨157,true,(101497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,3,4,false⟩) [617,57,41,570,34,600,618],⟨346,true,(69009/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [618,24,26],⟨134,true,(56091/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,620],⟨145,true,(194497/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [621,49,51],⟨345,true,(162009/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [51,615,524],⟨458,true,(174273/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [47,608,464,24,35,26,112],⟨178,true,(162757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [514,52,41,623,608,51,113],⟨167,true,(100903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [41,514,627],⟨127,true,(19359/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [619,26,626],⟨148,true,(367673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [622],⟨123,false,(143909/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [613,592,16,3,7,18,610],⟨235,true,(168251/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [612,52,620,26,629,625],⟨478,true,(111917/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,5,false⟩) [75,532,43,595,20,623,29],⟨156,true,(25933/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [75,516,44,616,20,623,29],⟨157,true,(40599/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [633,3,16],⟨16,true,(63133/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [613,633,16],⟨15,false,(185489/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [52,26,634],⟨145,true,(77799/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [632,26,626],⟨148,true,(183837/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,5,8⟩)) [35,624,631,47,112],⟨358,true,(149611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 4 5)) [599,32,637,44,20,516,70],⟨579,true,(8797/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,9))) [516,52,640],⟨459,true,(90537/250000)⟩⟩]

def recordsRootppmpmpmm : Array Endpoint := recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 562

private theorem areaRootppmpmpmmSlice0 :
    runArea tableRootppmpmpmm (seedRecords seedsRootppmpmpmm) ((stepsRootppmpmpmm.drop 0).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 12) := by decide +kernel

private theorem areaRootppmpmpmmSlice1 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 12) ((stepsRootppmpmpmm.drop 12).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 24) := by decide +kernel

private theorem areaRootppmpmpmmSlice2 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 24) ((stepsRootppmpmpmm.drop 24).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 36) := by decide +kernel

private theorem areaRootppmpmpmmSlice3 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 36) ((stepsRootppmpmpmm.drop 36).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 48) := by decide +kernel

private theorem areaRootppmpmpmmSlice4 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 48) ((stepsRootppmpmpmm.drop 48).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 60) := by decide +kernel

private theorem areaRootppmpmpmmSlice5 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 60) ((stepsRootppmpmpmm.drop 60).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 72) := by decide +kernel

private theorem areaRootppmpmpmmSlice6 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 72) ((stepsRootppmpmpmm.drop 72).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 84) := by decide +kernel

private theorem areaRootppmpmpmmSlice7 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 84) ((stepsRootppmpmpmm.drop 84).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 96) := by decide +kernel

private theorem areaRootppmpmpmmSlice8 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 96) ((stepsRootppmpmpmm.drop 96).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 108) := by decide +kernel

private theorem areaRootppmpmpmmSlice9 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 108) ((stepsRootppmpmpmm.drop 108).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 120) := by decide +kernel

private theorem areaRootppmpmpmmSlice10 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 120) ((stepsRootppmpmpmm.drop 120).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 132) := by decide +kernel

private theorem areaRootppmpmpmmSlice11 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 132) ((stepsRootppmpmpmm.drop 132).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 144) := by decide +kernel

private theorem areaRootppmpmpmmSlice12 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 144) ((stepsRootppmpmpmm.drop 144).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 156) := by decide +kernel

private theorem areaRootppmpmpmmSlice13 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 156) ((stepsRootppmpmpmm.drop 156).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 168) := by decide +kernel

private theorem areaRootppmpmpmmSlice14 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 168) ((stepsRootppmpmpmm.drop 168).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 180) := by decide +kernel

private theorem areaRootppmpmpmmSlice15 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 180) ((stepsRootppmpmpmm.drop 180).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 192) := by decide +kernel

private theorem areaRootppmpmpmmSlice16 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 192) ((stepsRootppmpmpmm.drop 192).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 204) := by decide +kernel

private theorem areaRootppmpmpmmSlice17 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 204) ((stepsRootppmpmpmm.drop 204).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 216) := by decide +kernel

private theorem areaRootppmpmpmmSlice18 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 216) ((stepsRootppmpmpmm.drop 216).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 228) := by decide +kernel

private theorem areaRootppmpmpmmSlice19 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 228) ((stepsRootppmpmpmm.drop 228).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 240) := by decide +kernel

private theorem areaRootppmpmpmmSlice20 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 240) ((stepsRootppmpmpmm.drop 240).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 252) := by decide +kernel

private theorem areaRootppmpmpmmSlice21 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 252) ((stepsRootppmpmpmm.drop 252).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 264) := by decide +kernel

private theorem areaRootppmpmpmmSlice22 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 264) ((stepsRootppmpmpmm.drop 264).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 276) := by decide +kernel

private theorem areaRootppmpmpmmSlice23 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 276) ((stepsRootppmpmpmm.drop 276).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 288) := by decide +kernel

private theorem areaRootppmpmpmmSlice24 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 288) ((stepsRootppmpmpmm.drop 288).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 300) := by decide +kernel

private theorem areaRootppmpmpmmSlice25 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 300) ((stepsRootppmpmpmm.drop 300).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 312) := by decide +kernel

private theorem areaRootppmpmpmmSlice26 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 312) ((stepsRootppmpmpmm.drop 312).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 324) := by decide +kernel

private theorem areaRootppmpmpmmSlice27 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 324) ((stepsRootppmpmpmm.drop 324).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 336) := by decide +kernel

private theorem areaRootppmpmpmmSlice28 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 336) ((stepsRootppmpmpmm.drop 336).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 348) := by decide +kernel

private theorem areaRootppmpmpmmSlice29 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 348) ((stepsRootppmpmpmm.drop 348).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 360) := by decide +kernel

private theorem areaRootppmpmpmmSlice30 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 360) ((stepsRootppmpmpmm.drop 360).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 372) := by decide +kernel

private theorem areaRootppmpmpmmSlice31 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 372) ((stepsRootppmpmpmm.drop 372).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 384) := by decide +kernel

private theorem areaRootppmpmpmmSlice32 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 384) ((stepsRootppmpmpmm.drop 384).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 396) := by decide +kernel

private theorem areaRootppmpmpmmSlice33 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 396) ((stepsRootppmpmpmm.drop 396).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 408) := by decide +kernel

private theorem areaRootppmpmpmmSlice34 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 408) ((stepsRootppmpmpmm.drop 408).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 420) := by decide +kernel

private theorem areaRootppmpmpmmSlice35 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 420) ((stepsRootppmpmpmm.drop 420).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 432) := by decide +kernel

private theorem areaRootppmpmpmmSlice36 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 432) ((stepsRootppmpmpmm.drop 432).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 444) := by decide +kernel

private theorem areaRootppmpmpmmSlice37 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 444) ((stepsRootppmpmpmm.drop 444).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 456) := by decide +kernel

private theorem areaRootppmpmpmmSlice38 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 456) ((stepsRootppmpmpmm.drop 456).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 468) := by decide +kernel

private theorem areaRootppmpmpmmSlice39 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 468) ((stepsRootppmpmpmm.drop 468).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 480) := by decide +kernel

private theorem areaRootppmpmpmmSlice40 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 480) ((stepsRootppmpmpmm.drop 480).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 492) := by decide +kernel

private theorem areaRootppmpmpmmSlice41 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 492) ((stepsRootppmpmpmm.drop 492).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 504) := by decide +kernel

private theorem areaRootppmpmpmmSlice42 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 504) ((stepsRootppmpmpmm.drop 504).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 516) := by decide +kernel

private theorem areaRootppmpmpmmSlice43 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 516) ((stepsRootppmpmpmm.drop 516).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 528) := by decide +kernel

private theorem areaRootppmpmpmmSlice44 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 528) ((stepsRootppmpmpmm.drop 528).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 540) := by decide +kernel

private theorem areaRootppmpmpmmSlice45 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 540) ((stepsRootppmpmpmm.drop 540).take 12) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 552) := by decide +kernel

private theorem areaRootppmpmpmmSlice46 :
    runArea tableRootppmpmpmm (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 552) ((stepsRootppmpmpmm.drop 552).take 10) =
      some (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 562) := by decide +kernel

theorem recordsRootppmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmm) : RecordsHold A recordsRootppmpmpmm := by
  have hsigns := signsRootppmpmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmpmm_sound S hp) (ancestorsRootppmpmpmm_sound S hp) seedsRootppmpmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 12) :=
    S.run_area hsigns hbase areaRootppmpmpmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 24) :=
    S.run_area hsigns h0 areaRootppmpmpmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 36) :=
    S.run_area hsigns h1 areaRootppmpmpmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 48) :=
    S.run_area hsigns h2 areaRootppmpmpmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 60) :=
    S.run_area hsigns h3 areaRootppmpmpmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 72) :=
    S.run_area hsigns h4 areaRootppmpmpmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 84) :=
    S.run_area hsigns h5 areaRootppmpmpmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 96) :=
    S.run_area hsigns h6 areaRootppmpmpmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 108) :=
    S.run_area hsigns h7 areaRootppmpmpmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 120) :=
    S.run_area hsigns h8 areaRootppmpmpmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 132) :=
    S.run_area hsigns h9 areaRootppmpmpmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 144) :=
    S.run_area hsigns h10 areaRootppmpmpmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 156) :=
    S.run_area hsigns h11 areaRootppmpmpmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 168) :=
    S.run_area hsigns h12 areaRootppmpmpmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 180) :=
    S.run_area hsigns h13 areaRootppmpmpmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 192) :=
    S.run_area hsigns h14 areaRootppmpmpmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 204) :=
    S.run_area hsigns h15 areaRootppmpmpmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 216) :=
    S.run_area hsigns h16 areaRootppmpmpmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 228) :=
    S.run_area hsigns h17 areaRootppmpmpmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 240) :=
    S.run_area hsigns h18 areaRootppmpmpmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 252) :=
    S.run_area hsigns h19 areaRootppmpmpmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 264) :=
    S.run_area hsigns h20 areaRootppmpmpmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 276) :=
    S.run_area hsigns h21 areaRootppmpmpmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 288) :=
    S.run_area hsigns h22 areaRootppmpmpmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 300) :=
    S.run_area hsigns h23 areaRootppmpmpmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 312) :=
    S.run_area hsigns h24 areaRootppmpmpmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 324) :=
    S.run_area hsigns h25 areaRootppmpmpmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 336) :=
    S.run_area hsigns h26 areaRootppmpmpmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 348) :=
    S.run_area hsigns h27 areaRootppmpmpmmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 360) :=
    S.run_area hsigns h28 areaRootppmpmpmmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 372) :=
    S.run_area hsigns h29 areaRootppmpmpmmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 384) :=
    S.run_area hsigns h30 areaRootppmpmpmmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 396) :=
    S.run_area hsigns h31 areaRootppmpmpmmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 408) :=
    S.run_area hsigns h32 areaRootppmpmpmmSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 420) :=
    S.run_area hsigns h33 areaRootppmpmpmmSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 432) :=
    S.run_area hsigns h34 areaRootppmpmpmmSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 444) :=
    S.run_area hsigns h35 areaRootppmpmpmmSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 456) :=
    S.run_area hsigns h36 areaRootppmpmpmmSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 468) :=
    S.run_area hsigns h37 areaRootppmpmpmmSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 480) :=
    S.run_area hsigns h38 areaRootppmpmpmmSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 492) :=
    S.run_area hsigns h39 areaRootppmpmpmmSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 504) :=
    S.run_area hsigns h40 areaRootppmpmpmmSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 516) :=
    S.run_area hsigns h41 areaRootppmpmpmmSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 528) :=
    S.run_area hsigns h42 areaRootppmpmpmmSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 540) :=
    S.run_area hsigns h43 areaRootppmpmpmmSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 552) :=
    S.run_area hsigns h44 areaRootppmpmpmmSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootppmpmpmm stepsRootppmpmpmm 562) :=
    S.run_area hsigns h45 areaRootppmpmpmmSlice46
  exact h46

def factorsRootppmpmpmm : List PhysicalFactor := [
   ⟨.quadArea (1,2,8,3) true (.original (.scalar 630)) [6] 519 18 603 35,[((-2467941/125000000),[]),((-4169497/20000000),[0,1]),((4169497/20000000),[0,10]),((-10221403/20000000),[1,2]),((143909/200000),[1,11]),((10221403/20000000),[2,10]),((-10221403/20000000),[11])]⟩,
   ⟨.quadArea (1,2,8,4) true (.original (.scalar 70)) [6,7] 519 19 638 464,[((-24410060697/500000000000),[]),((-471/15625),[0,1]),((471/15625),[0,10]),((-826781/1000000),[1]),((34277/40000),[1,11]),((-826781/1000000),[3,11]),((826781/1000000),[10])]⟩,
   ⟨.quadArea (4,1,2,8) false (.original (.contact 1)) [6,7] 19 638 464 519,[((-5501515173/250000000000),[]),(1,[0,1,3]),((-1),[0,1,10]),((-826781/1000000),[0,3]),((826781/1000000),[0,10]),((-826781/1000000),[1]),((-1),[1,3,11]),(1,[1,10]),((826781/1000000),[1,11])]⟩,
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 70)) [6,7] 19 99 27 38,[((-32271/500000),[]),((-7631/250000),[0,1]),((-826401/1000000),[0,3]),((34277/40000),[0,12]),((7631/250000),[1,13]),((826401/1000000),[3,13]),((-826401/1000000),[12])]⟩,
   ⟨.quadArea (4,1,8,3) true (.original (.contact 2)) [7] 638 622 47 603,[((-2467941/125000000),[]),((492751/1000000),[0]),((-1),[0,2,3]),(1,[0,2,10]),((507249/1000000),[0,3]),((-1),[0,10]),(1,[2,3,11]),((-507249/1000000),[2,10]),((-507249/1000000),[3,11]),((507249/1000000),[10]),((-492751/1000000),[11])]⟩,
   ⟨.quadArea (4,9,2,8) false (.original (.scalar 75)) [6,7] 38 606 464 560,[((-40955901107/1000000000000),[]),((-826781/1000000),[1]),((826781/1000000),[1,11]),((-750779/1000000),[3,11]),((-38001/500000),[3,13]),((750779/1000000),[10]),((38001/500000),[10,13]),((-38001/500000),[11,12]),((38001/500000),[12])]⟩,
   ⟨.endpoint (2,3,4) true 112,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (1,2,3) true 630,[((143909/200000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,2,8) true 67,[((21/50),[]),((-1),[1,11])]⟩,
   ⟨.endpoint (0,1,5) false 636,[((185489/500000),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 613,[((593643/1000000),[]),((-1),[0,6])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.relation (.anchorQuad false) true,[(1,[0,1]),((-1),[0,3]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 35,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,7) true 616,[((-164849/1000000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,9) true 38,[((-347/500),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,4,5) true 599,[((-180481/500000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,4,6) true 595,[((-169407/1000000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) true 44,[((-279/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 560,[((-308447/1000000),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,6,7) false 41,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 43,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 47,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,5) true 624,[((337991/500000),[]),((-1),[2,3]),(1,[2,4]),(1,[3,5]),((-1),[4]),((-1),[5])]⟩,
   ⟨.endpoint (3,5,8) true 639,[((-149611/1000000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) false 49,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 614,[((-2357/20000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,5,7) false 52,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 641,[((-90537/250000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) false 53,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 532,[((-34901/125000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,7) true 628,[((-19359/62500),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,3,4) true 622,[((143909/200000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,7) true 24,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,8) false 603,[((-26537/125000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,4,7) false 26,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 27,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,5) false 637,[((-77799/200000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,7,9) true 32,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,9) true 29,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,3,5) true 602,[((-126949/1000000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 582,[((-1818/15625),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,9) false 6,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 635,[((-63133/200000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) false 16,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,6,8) false 524,[((-24643/250000),[]),((-1),[4,7]),(1,[4,11]),(1,[5,6]),((-1),[5,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (6,8,9) true 60,[((-93/1000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.spread (1,5,3,4) 6 7 1 3 true (1457/250),[((114499/250000),[]),(1,[0,3]),((-1),[0,4]),(1,[0,6]),((-1),[0,8]),((-1),[2,3]),(1,[2,4]),((-1),[2,6]),(1,[2,8]),((-1),[5]),(1,[7]),((-1),[9])]⟩,
   ⟨.quadSupport (1,2,8,3) true (.original (.scalar 630)) [6] (.standard 0),[((-36029/200000),[0,1]),((36029/200000),[0,10]),((-2697/5000),[1,2]),((143909/200000),[1,11]),((2697/5000),[2,10]),((-2697/5000),[11])]⟩,
   ⟨.quadSupport (1,2,8,4) true (.original (.scalar 70)) [6,7] (.standard 1),[((-7277/1000000),[0,1]),((7277/1000000),[0,10]),((-53103/62500),[1]),((34277/40000),[1,11]),((-53103/62500),[3,11]),((53103/62500),[10])]⟩,
   ⟨.quadSupport (1,2,4,9) false (.original (.scalar 70)) [6,7] (.opposite [] [6,7] (139/10)),[((17431/40000),[0,1]),((-12927/10000),[0,3]),((34277/40000),[0,12]),((-17431/40000),[1,13]),((12927/10000),[3,13]),((-12927/10000),[12])]⟩]

def polynomialsRootppmpmpmm : List Polynomial := factorsRootppmpmpmm.map PhysicalFactor.polynomial

theorem factorsRootppmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmm) : ∀ p ∈ polynomialsRootppmpmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpmpmm_sound S hp) (signsRootppmpmpmm_sound S hp) (recordsRootppmpmpmm_sound S hp)
  decide +kernel

def midRootppmpmpmm : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(292323/500000)),((318439/1000000),(171459/200000)),((230007/1000000),(84319/125000)),((215691/1000000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

def boxRootppmpmpmm : Box := [((201279/250000),(207297/250000)),((201279/250000),(407533/500000)),((317669/500000),(33079/50000)),((201279/250000),(407533/500000)),((124971/1000000),(98359/500000)),((27121/100000),(333641/1000000)),((500803/1000000),(545531/1000000)),((498091/1000000),(8506/15625)),((61727/125000),(108539/200000)),((160217/200000),(417959/500000)),((495833/500000),1),((3249/20000),(94451/500000)),((55723/500000),(24521/200000)),((486879/500000),1)]

def cutsRootppmpmpmm : List Cut := [
   ⟨6,3,true,(209477/500000)⟩,
   ⟨7,2,false,(151009/200000)⟩,
   ⟨15,3,true,(157873/200000)⟩,
   ⟨15,12,false,(6517/40000)⟩,
   ⟨34,11,false,(577563/1000000)⟩,
   ⟨32,2,false,(363181/500000)⟩,
   ⟨24,11,false,(111797/200000)⟩,
   ⟨23,4,false,(279081/500000)⟩,
   ⟨28,5,false,(258819/500000)⟩,
   ⟨9,4,false,(534551/1000000)⟩,
   ⟨26,11,false,(553451/1000000)⟩,
   ⟨30,7,false,(157047/250000)⟩,
   ⟨44,6,true,(72059/200000)⟩,
   ⟨10,6,false,(427697/500000)⟩,
   ⟨38,8,true,(232347/1000000)⟩,
   ⟨31,8,true,(238123/1000000)⟩,
   ⟨18,8,true,(83661/200000)⟩,
   ⟨27,8,false,(69521/100000)⟩,
   ⟨20,6,false,(705993/1000000)⟩,
   ⟨37,5,false,(249729/500000)⟩,
   ⟨16,4,false,(495963/1000000)⟩,
   ⟨14,8,false,(173019/250000)⟩,
   ⟨40,5,true,(33287/200000)⟩,
   ⟨46,7,true,(237851/1000000)⟩,
   ⟨41,7,true,(250381/1000000)⟩,
   ⟨17,6,false,(343759/500000)⟩,
   ⟨48,1,true,(157873/200000)⟩,
   ⟨49,0,true,(157873/200000)⟩,
   ⟨53,10,true,(91539/125000)⟩,
   ⟨0,10,true,(29917/40000)⟩,
   ⟨54,10,true,(49103/62500)⟩,
   ⟨1,10,true,(16623/20000)⟩,
   ⟨2,10,true,(832173/1000000)⟩,
   ⟨55,13,true,(875013/1000000)⟩,
   ⟨3,13,true,(898937/1000000)⟩,
   ⟨4,11,false,(551721/1000000)⟩,
   ⟨50,2,false,(347873/500000)⟩,
   ⟨51,7,false,(618937/1000000)⟩,
   ⟨5,10,true,(172943/200000)⟩,
   ⟨8,11,false,(266037/500000)⟩,
   ⟨13,1,false,(841627/1000000)⟩,
   ⟨13,2,true,(550049/1000000)⟩,
   ⟨13,10,true,(95589/100000)⟩,
   ⟨13,11,false,(15889/62500)⟩,
   ⟨19,11,true,(143163/1000000)⟩,
   ⟨15,3,true,(397741/500000)⟩,
   ⟨22,3,false,(855987/1000000)⟩,
   ⟨36,0,false,(437987/500000)⟩,
   ⟨36,13,true,(924131/1000000)⟩,
   ⟨23,4,false,(56781/125000)⟩,
   ⟨43,4,true,(106167/1000000)⟩,
   ⟨44,6,true,(180179/500000)⟩,
   ⟨21,6,true,(432413/1000000)⟩,
   ⟨21,7,true,(273879/1000000)⟩,
   ⟨18,8,true,(226767/500000)⟩,
   ⟨25,5,false,(247341/500000)⟩,
   ⟨25,7,true,(19729/62500)⟩,
   ⟨33,9,true,(35837/50000)⟩,
   ⟨45,5,true,(92007/500000)⟩,
   ⟨27,8,false,(674373/1000000)⟩,
   ⟨20,6,false,(67261/100000)⟩,
   ⟨37,5,false,(487351/1000000)⟩,
   ⟨40,5,true,(92673/500000)⟩,
   ⟨41,7,true,(1771/5000)⟩,
   ⟨48,1,true,(397741/500000)⟩,
   ⟨48,3,false,(841627/1000000)⟩,
   ⟨49,0,true,(397741/500000)⟩,
   ⟨50,2,false,(683719/1000000)⟩,
   ⟨51,7,false,(604163/1000000)⟩,
   ⟨42,12,true,(106167/1000000)⟩,
   ⟨13,1,false,(165591/200000)⟩,
   ⟨13,2,true,(59789/100000)⟩,
   ⟨13,10,true,(487163/500000)⟩,
   ⟨13,11,false,(3578/15625)⟩,
   ⟨19,11,true,(150771/1000000)⟩,
   ⟨15,3,true,(159577/200000)⟩,
   ⟨15,12,false,(147627/1000000)⟩,
   ⟨22,3,false,(26273/31250)⟩,
   ⟨36,0,false,(218349/250000)⟩,
   ⟨36,13,true,(37277/40000)⟩,
   ⟨23,4,false,(200783/500000)⟩,
   ⟨43,4,true,(1331/12500)⟩,
   ⟨21,6,true,(89679/200000)⟩,
   ⟨18,8,true,(456817/1000000)⟩,
   ⟨25,5,false,(439453/1000000)⟩,
   ⟨25,7,true,(186517/500000)⟩,
   ⟨33,9,true,(755231/1000000)⟩,
   ⟨45,5,true,(197321/1000000)⟩,
   ⟨27,8,false,(81213/125000)⟩,
   ⟨20,6,false,(643059/1000000)⟩,
   ⟨29,8,false,(129817/200000)⟩,
   ⟨41,7,true,(192221/500000)⟩,
   ⟨48,1,true,(159577/200000)⟩,
   ⟨48,3,false,(165591/200000)⟩,
   ⟨49,0,true,(159577/200000)⟩,
   ⟨50,0,false,(870143/1000000)⟩,
   ⟨50,2,false,(675897/1000000)⟩,
   ⟨51,7,false,(588763/1000000)⟩,
   ⟨42,12,true,(53439/500000)⟩,
   ⟨13,1,false,(8229/10000)⟩,
   ⟨13,2,true,(122181/200000)⟩,
   ⟨13,10,true,(196113/200000)⟩,
   ⟨13,11,false,(215763/1000000)⟩,
   ⟨19,11,true,(153879/1000000)⟩,
   ⟨15,3,true,(799269/1000000)⟩,
   ⟨15,12,false,(26791/200000)⟩,
   ⟨36,13,true,(9363/10000)⟩,
   ⟨23,4,false,(380617/1000000)⟩,
   ⟨43,4,true,(53439/500000)⟩,
   ⟨35,9,false,(859621/1000000)⟩,
   ⟨21,6,true,(462693/1000000)⟩,
   ⟨18,8,true,(461449/1000000)⟩,
   ⟨25,5,false,(51537/125000)⟩,
   ⟨25,7,true,(16091/40000)⟩,
   ⟨33,9,true,(769519/1000000)⟩,
   ⟨45,5,true,(5287/25000)⟩,
   ⟨27,8,false,(315187/500000)⟩,
   ⟨20,6,false,(624617/1000000)⟩,
   ⟨29,8,false,(624611/1000000)⟩,
   ⟨48,1,true,(799269/1000000)⟩,
   ⟨48,3,false,(8229/10000)⟩,
   ⟨49,0,true,(799269/1000000)⟩,
   ⟨50,0,false,(213943/250000)⟩,
   ⟨50,2,false,(67223/100000)⟩,
   ⟨50,13,true,(37547/40000)⟩,
   ⟨51,7,false,(290331/500000)⟩,
   ⟨42,12,true,(108673/1000000)⟩,
   ⟨13,1,false,(164117/200000)⟩,
   ⟨13,2,true,(123437/200000)⟩,
   ⟨13,10,true,(983563/1000000)⟩,
   ⟨13,11,false,(52231/250000)⟩,
   ⟨19,11,true,(6239/40000)⟩,
   ⟨15,3,true,(400751/500000)⟩,
   ⟨15,12,false,(1289/10000)⟩,
   ⟨36,13,true,(117349/125000)⟩,
   ⟨23,4,false,(363959/1000000)⟩,
   ⟨43,4,true,(108673/1000000)⟩,
   ⟨38,13,true,(471011/500000)⟩,
   ⟨35,9,false,(106529/125000)⟩,
   ⟨21,6,true,(472309/1000000)⟩,
   ⟨18,8,true,(470669/1000000)⟩,
   ⟨25,5,false,(99231/250000)⟩,
   ⟨25,7,true,(426809/1000000)⟩,
   ⟨33,9,true,(778537/1000000)⟩,
   ⟨45,4,false,(181493/500000)⟩,
   ⟨45,5,true,(55787/250000)⟩,
   ⟨27,8,false,(123141/200000)⟩,
   ⟨20,6,false,(304427/500000)⟩,
   ⟨29,8,false,(60547/100000)⟩,
   ⟨48,1,true,(400751/500000)⟩,
   ⟨48,3,false,(164117/200000)⟩,
   ⟨49,0,true,(400751/500000)⟩,
   ⟨50,0,false,(848689/1000000)⟩,
   ⟨50,2,false,(16711/25000)⟩,
   ⟨50,13,true,(189749/200000)⟩,
   ⟨51,7,false,(573823/1000000)⟩,
   ⟨42,12,true,(5479/50000)⟩,
   ⟨13,1,false,(32741/40000)⟩,
   ⟨13,2,true,(624493/1000000)⟩,
   ⟨13,10,true,(986949/1000000)⟩,
   ⟨13,11,false,(99961/500000)⟩,
   ⟨19,11,true,(158903/1000000)⟩,
   ⟨15,3,true,(200693/250000)⟩,
   ⟨15,12,false,(25317/200000)⟩,
   ⟨23,4,false,(173959/500000)⟩,
   ⟨43,4,true,(5479/50000)⟩,
   ⟨38,13,true,(9503/10000)⟩,
   ⟨35,9,false,(847001/1000000)⟩,
   ⟨21,6,true,(12039/25000)⟩,
   ⟨18,8,true,(29899/62500)⟩,
   ⟨25,5,false,(190689/500000)⟩,
   ⟨25,7,true,(224011/500000)⟩,
   ⟨33,9,true,(12302/15625)⟩,
   ⟨45,4,false,(310707/1000000)⟩,
   ⟨45,5,true,(233379/1000000)⟩,
   ⟨47,7,false,(568353/1000000)⟩,
   ⟨27,8,false,(119503/200000)⟩,
   ⟨20,6,false,(591823/1000000)⟩,
   ⟨29,8,false,(147173/250000)⟩,
   ⟨48,1,true,(200693/250000)⟩,
   ⟨48,3,false,(32741/40000)⟩,
   ⟨49,0,true,(200693/250000)⟩,
   ⟨50,0,false,(210233/250000)⟩,
   ⟨50,2,false,(166501/250000)⟩,
   ⟨50,13,true,(958489/1000000)⟩,
   ⟨51,7,false,(141913/250000)⟩,
   ⟨42,12,true,(110591/1000000)⟩,
   ⟨13,1,false,(163321/200000)⟩,
   ⟨13,2,true,(315219/500000)⟩,
   ⟨13,10,true,(989467/1000000)⟩,
   ⟨13,11,false,(194469/1000000)⟩,
   ⟨19,11,true,(160679/1000000)⟩,
   ⟨15,3,true,(80407/100000)⟩,
   ⟨15,12,false,(4981/40000)⟩,
   ⟨43,4,true,(110591/1000000)⟩,
   ⟨35,9,false,(841731/1000000)⟩,
   ⟨21,6,true,(61233/125000)⟩,
   ⟨18,8,true,(485991/1000000)⟩,
   ⟨25,5,false,(181649/500000)⟩,
   ⟨25,7,true,(471501/1000000)⟩,
   ⟨33,9,true,(9929/12500)⟩,
   ⟨45,4,false,(129383/500000)⟩,
   ⟨45,5,true,(3832/15625)⟩,
   ⟨47,6,false,(291731/500000)⟩,
   ⟨47,7,false,(557621/1000000)⟩,
   ⟨27,8,false,(577927/1000000)⟩,
   ⟨20,6,false,(286211/500000)⟩,
   ⟨29,8,false,(113771/200000)⟩,
   ⟨48,1,true,(80407/100000)⟩,
   ⟨48,3,false,(163321/200000)⟩,
   ⟨49,0,true,(80407/100000)⟩,
   ⟨50,0,false,(417241/500000)⟩,
   ⟨50,2,false,(663561/1000000)⟩,
   ⟨50,13,true,(966877/1000000)⟩,
   ⟨42,12,true,(55723/500000)⟩,
   ⟨13,1,false,(407533/500000)⟩,
   ⟨13,2,true,(317669/500000)⟩,
   ⟨13,10,true,(495833/500000)⟩,
   ⟨13,11,false,(94451/500000)⟩,
   ⟨19,11,true,(3249/20000)⟩,
   ⟨15,3,true,(201279/250000)⟩,
   ⟨15,12,false,(24521/200000)⟩,
   ⟨39,4,true,(124971/1000000)⟩,
   ⟨35,9,false,(417959/500000)⟩,
   ⟨21,6,true,(500803/1000000)⟩,
   ⟨18,8,true,(61727/125000)⟩,
   ⟨25,5,false,(333641/1000000)⟩,
   ⟨25,7,true,(498091/1000000)⟩,
   ⟨33,9,true,(160217/200000)⟩,
   ⟨45,4,false,(98359/500000)⟩,
   ⟨45,5,true,(27121/100000)⟩,
   ⟨47,6,false,(3443/6250)⟩,
   ⟨47,7,false,(8506/15625)⟩,
   ⟨27,8,false,(549433/1000000)⟩,
   ⟨20,6,false,(545531/1000000)⟩,
   ⟨29,8,false,(108539/200000)⟩,
   ⟨48,1,true,(201279/250000)⟩,
   ⟨48,3,false,(407533/500000)⟩,
   ⟨49,0,true,(201279/250000)⟩,
   ⟨50,0,false,(207297/250000)⟩,
   ⟨50,2,false,(33079/50000)⟩,
   ⟨50,13,true,(486879/500000)⟩]

theorem midRootppmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmm) : midRootppmpmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmm) : boxRootppmpmpmm.Holds x := by
  have hb := midRootppmpmpmm_sound S hp
  have hf := factorsRootppmpmpmm_sound S hp
  have b0 : Box.Holds [((157873/200000),(876129/1000000)),((157873/200000),(34277/40000)),((93/250),(363181/500000)),((157873/200000),(34277/40000)),((53073/500000),(495963/1000000)),((33287/200000),(249729/500000)),((72059/200000),(343759/500000)),((250381/1000000),(157047/250000)),((83661/200000),(173019/250000)),((139893/250000),(86261/100000)),((16623/20000),1),((108527/1000000),(553451/1000000)),((53073/500000),(6517/40000)),((840431/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((157873/200000),(437987/500000)),((157873/200000),(841627/1000000)),((550049/1000000),(347873/500000)),((397741/500000),(855987/1000000)),((106167/1000000),(56781/125000)),((92673/500000),(487351/1000000)),((432413/1000000),(67261/100000)),((1771/5000),(618937/1000000)),((226767/500000),(674373/1000000)),((35837/50000),(86261/100000)),((95589/100000),1),((143163/1000000),(15889/62500)),((53073/500000),(6517/40000)),((924131/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmpmpmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((159577/200000),(870143/1000000)),((159577/200000),(165591/200000)),((59789/100000),(683719/1000000)),((159577/200000),(165591/200000)),((1331/12500),(200783/500000)),((197321/1000000),(439453/1000000)),((89679/200000),(643059/1000000)),((192221/500000),(604163/1000000)),((456817/1000000),(129817/200000)),((755231/1000000),(86261/100000)),((487163/500000),1),((150771/1000000),(3578/15625)),((106167/1000000),(147627/1000000)),((37277/40000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppmpmpmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((799269/1000000),(213943/250000)),((799269/1000000),(164117/200000)),((122181/200000),(67223/100000)),((799269/1000000),(8229/10000)),((53439/500000),(380617/1000000)),((5287/25000),(51537/125000)),((462693/1000000),(624617/1000000)),((16091/40000),(290331/500000)),((461449/1000000),(624611/1000000)),((769519/1000000),(859621/1000000)),((196113/200000),1),((153879/1000000),(215763/1000000)),((108673/1000000),(26791/200000)),((37547/40000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppmpmpmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((400751/500000),(848689/1000000)),((400751/500000),(32741/40000)),((624493/1000000),(16711/25000)),((400751/500000),(164117/200000)),((108673/1000000),(181493/500000)),((55787/250000),(99231/250000)),((472309/1000000),(304427/500000)),((426809/1000000),(573823/1000000)),((470669/1000000),(60547/100000)),((778537/1000000),(106529/125000)),((986949/1000000),1),((6239/40000),(52231/250000)),((5479/50000),(1289/10000)),((189749/200000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppmpmpmm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((200693/250000),(210233/250000)),((200693/250000),(163321/200000)),((315219/500000),(166501/250000)),((200693/250000),(32741/40000)),((5479/50000),(310707/1000000)),((233379/1000000),(190689/500000)),((12039/25000),(591823/1000000)),((224011/500000),(141913/250000)),((29899/62500),(147173/250000)),((12302/15625),(847001/1000000)),((989467/1000000),1),((160679/1000000),(194469/1000000)),((110591/1000000),(25317/200000)),((958489/1000000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootppmpmpmm.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((80407/100000),(417241/500000)),((80407/100000),(407533/500000)),((317669/500000),(663561/1000000)),((201279/250000),(163321/200000)),((124971/1000000),(129383/500000)),((3832/15625),(181649/500000)),((61233/125000),(286211/500000)),((471501/1000000),(557621/1000000)),((485991/1000000),(113771/200000)),((9929/12500),(417959/500000)),((495833/500000),1),((3249/20000),(94451/500000)),((55723/500000),(24521/200000)),((966877/1000000),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootppmpmpmm.drop 192).take 32) (by decide +kernel)
  have b7 : Box.Holds [((201279/250000),(207297/250000)),((201279/250000),(407533/500000)),((317669/500000),(33079/50000)),((201279/250000),(407533/500000)),((124971/1000000),(98359/500000)),((27121/100000),(333641/1000000)),((500803/1000000),(545531/1000000)),((498091/1000000),(8506/15625)),((61727/125000),(108539/200000)),((160217/200000),(417959/500000)),((495833/500000),1),((3249/20000),(94451/500000)),((55723/500000),(24521/200000)),((486879/500000),1)] x :=
    refineBox_sound b6 hf (cs := (cutsRootppmpmpmm.drop 224).take 18) (by decide +kernel)
  exact b7

def combinationRootppmpmpmm : Combination := ⟨[.coordinate 10 true,.coordinate 2 false,.coordinate 13 true,.coordinate 13 false,.coordinate 0 false,.physical 48,.coordinate 12 false,.physical 49,.coordinate 0 true,.coordinate 1 true,.coordinate 6 true,.coordinate 7 true,.coordinate 12 true,.coordinate 2 true,.coordinate 7 false,.coordinate 3 true,.coordinate 11 false,.coordinate 5 false,.coordinate 9 false,.coordinate 4 false,.coordinate 10 false,.coordinate 4 true,.coordinate 8 true,.coordinate 11 true,.coordinate 1 false,.coordinate 9 true,.coordinate 5 true,.coordinate 6 false,.coordinate 3 false,.physical 13,.physical 19,.physical 15,.physical 22,.physical 39,.physical 21,.physical 25,.physical 45,.physical 47,.physical 20,.physical 29,.physical 52,.physical 50,.physical 51,.physical 11,.physical 12],
   [(3,[0,1]),
    (8,[2,3]),
    (1,[4,5]),
    (2,[6,7]),
    (1,[3,7]),
    (1,[6,8,9]),
    (3,[3,8,9]),
    (3,[3,8,10]),
    (12,[6,8,11]),
    (24,[6,8,12]),
    (14,[3,8,12]),
    (1,[9,13,14]),
    (19,[9,15,16]),
    (1,[9,10,16]),
    (7,[9,12,14]),
    (2,[2,9,17]),
    (21,[2,9,14]),
    (4,[2,9,18]),
    (1,[1,9,16]),
    (1,[9,14,19]),
    (2,[9,14,17]),
    (2,[13,13,20]),
    (2,[13,15,17]),
    (19,[13,15,20]),
    (1,[1,13,21]),
    (5,[10,13,17]),
    (3,[3,13,22]),
    (4,[13,20,23]),
    (17,[12,13,20]),
    (5,[3,13,24]),
    (3,[13,14,19]),
    (1,[13,19,20]),
    (2,[13,17,20]),
    (2,[6,7,13]),
    (4,[3,15,25]),
    (32,[3,15,23]),
    (6,[2,5,15]),
    (1,[1,21,23]),
    (19,[1,2,21]),
    (17,[2,3,21]),
    (2,[4,7,21]),
    (8,[11,26,27]),
    (1,[23,26,27]),
    (2,[1,6,26]),
    (2,[6,26,28]),
    (17,[3,6,26]),
    (1,[10,11,16]),
    (2,[0,10,17]),
    (14,[10,12,17]),
    (13,[10,12,16]),
    (34,[2,10,17]),
    (31,[2,10,16]),
    (1,[1,10,16]),
    (1,[11,12,14]),
    (1,[11,24,28]),
    (2,[1,11,27]),
    (1,[1,6,11]),
    (4,[3,11,28]),
    (1,[3,11,27]),
    (1,[11,14,20]),
    (8,[2,14,22]),
    (2,[0,3,23]),
    (40,[0,1,2]),
    (25,[0,2,3]),
    (2,[0,14,16]),
    (13,[0,6,14]),
    (1,[23,23,24]),
    (3,[23,23,28]),
    (2,[23,23,27]),
    (25,[3,6,23]),
    (6,[12,12,14]),
    (7,[2,12,14]),
    (15,[2,5,12]),
    (21,[2,2,5]),
    (6,[2,4,5]),
    (18,[2,3,24]),
    (38,[1,2,28]),
    (4,[2,5,17]),
    (7,[2,3,27]),
    (31,[2,14,20]),
    (2,[2,6,7]),
    (2,[4,5,17]),
    (2,[4,6,7]),
    (100,[1,24,28]),
    (1,[3,24,28]),
    (1,[1,6,19]),
    (2,[1,7,19]),
    (17,[6,16,28]),
    (12,[5,16,28]),
    (2,[6,16,19]),
    (20,[3,6,19]),
    (3,[3,7,19]),
    (2,[5,14,17]),
    (13,[3,6,20]),
    (4,[3,5,16]),
    (7,[15,29]),
    (1,[10,29]),
    (1,[23,29]),
    (4,[2,29]),
    (8,[3,30]),
    (3,[31]),
    (6,[15,31]),
    (11,[12,31]),
    (21,[2,31]),
    (2,[19,31]),
    (1,[17,31]),
    (4,[32]),
    (2,[13,32]),
    (12,[15,32]),
    (3,[23,32]),
    (17,[12,32]),
    (35,[2,32]),
    (2,[19,32]),
    (2,[17,32]),
    (7,[33]),
    (2,[13,33]),
    (2,[15,33]),
    (12,[11,33]),
    (20,[12,33]),
    (17,[2,33]),
    (2,[4,33]),
    (1,[34]),
    (1,[13,34]),
    (7,[12,34]),
    (25,[2,34]),
    (1,[19,34]),
    (4,[17,34]),
    (2,[35]),
    (1,[13,35]),
    (2,[11,35]),
    (2,[0,35]),
    (1,[23,35]),
    (1,[12,35]),
    (14,[2,35]),
    (3,[36]),
    (3,[13,36]),
    (6,[11,36]),
    (13,[12,36]),
    (24,[2,36]),
    (3,[4,36]),
    (2,[37]),
    (1,[11,37]),
    (2,[23,37]),
    (13,[12,37]),
    (32,[2,37]),
    (2,[19,37]),
    (4,[2,38]),
    (4,[2,39]),
    (3,[2,40]),
    (4,[12,41]),
    (1,[9,42]),
    (2,[17,42]),
    (1,[43]),
    (9,[2,43]),
    (1,[19,43]),
    (2,[17,43]),
    (2,[12,44]),
    (2,[19,44])]⟩

theorem terminalRootppmpmpmm_checked : combinationRootppmpmpmm.check polynomialsRootppmpmpmm boxRootppmpmpmm = true := by decide +kernel

theorem caseRootppmpmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpmpmm) : False :=
  Combination.false_of_check (boxRootppmpmpmm_sound S hp) (factorsRootppmpmpmm_sound S hp) terminalRootppmpmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
