module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmpm

/-! Exact signed and affine deductions for rootpmmppmpmm. -/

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

def pathRootpmmppmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) false]

def inputRootpmmppmpmm : Box := [((404761/500000),(873339/1000000)),((313699/500000),(873339/1000000)),((18359/31250),(873339/1000000)),((313699/500000),(873339/1000000)),((181739/1000000),(118037/250000)),((199769/1000000),(509787/1000000)),((794651/1000000),(171459/200000)),((74347/250000),(693549/1000000)),((3022/15625),(118037/250000)),((432551/1000000),(724307/1000000)),((787169/1000000),1),((53241/500000),(105113/250000)),((139153/1000000),(192547/500000)),((18927/20000),1)]

theorem inputRootpmmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmm) : inputRootpmmppmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpmm) (by decide +kernel) hp))) (boxRootpmmppmpm_sound S (scope_sound (earlier := pathRootpmmppmpm) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmpmm : List SignStep := [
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
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,5,8) true),
   .capacity ⟨(0,3,7),[5],6,Bracket.fact (0,3,6) false⟩ true (9541908139/15625000000) .box,
   .capacity ⟨(1,3,5),[7],6,Bracket.fact (3,5,6) true⟩ false (67357/100000) .box]

def tableRootpmmppmpmm : List SFact := conclusions (initial ++ pathRootpmmppmpmm) traceRootpmmppmpmm

theorem signsRootpmmppmpmm_checked :
    replaySigns inputRootpmmppmpmm (initial ++ pathRootpmmppmpmm) traceRootpmmppmpmm = some tableRootpmmppmpmm := by decide +kernel

theorem signsRootpmmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmm) : AllHold (SFact.Holds V) tableRootpmmppmpmm :=
  S.stage_signs hp (inputRootpmmppmpmm_sound S hp) signsRootpmmppmpmm_checked

def seedsRootpmmppmpmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(126973120939/250000000000)),
   (.floor (0,1,3) false,(404761/500000)),
   (.floor (0,1,4) false,(126973120939/250000000000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.floor (0,2,4) true,(313699/500000)),
   (.floor (0,2,6) true,(23322579553/125000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨37,true,(39867/125000)⟩ 0,(39867/125000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(313699/500000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(126661/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(40670371591/100000000000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cap (0,1,2) false .box,(762721008921/1000000000000)),
   (.cap (0,1,3) false .box,(873339/1000000)),
   (.cap (0,1,6) false .box,(149741831601/200000000000)),
   (.cap (0,1,8) false .box,(873339/1000000)),
   (.cap (0,1,9) false .box,(168158804433/500000000000)),
   (.cap (0,2,3) true .box,(762721008921/1000000000000)),
   (.cap (0,3,8) false .box,(766857/1000000)),
   (.cap (0,3,9) true .box,(28695290073/31250000000)),
   (.cap (1,2,3) true .box,(873339/1000000)),
   (.cap (1,2,9) true .box,(47809393111/100000000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 1,(153/500)),
   (.cap (1,3,8) false .box,(766857/1000000)),
   (.cap (1,4,9) true .box,(34961570227/250000000000)),
   (.cap (1,8,9) true .box,(360323817/781250000)),
   (.cap (2,3,4) true .box,(186301/500000)),
   (.cap (2,3,6) true .box,(80079307017/500000000000)),
   (.cap (2,3,8) false .box,(142866225957/500000000000)),
   (.cap (2,3,9) true .box,(159801080011/200000000000)),
   (.cap (3,6,8) true .box,(157473318093/1000000000000))]

def ancestorsRootpmmppmpmm : Array Endpoint := #[
   recordAt recordsRootpmmppmpm 70,
   recordAt recordsRootpmmppmpm 40]

theorem seedsRootpmmppmpmm_checked :
    (seedsRootpmmppmpmm.all (fun (b,v) => b.check inputRootpmmppmpmm tableRootpmmppmpmm ancestorsRootpmmppmpmm v)) = true := by decide +kernel

theorem ancestorsRootpmmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmm) : RecordsHold A ancestorsRootpmmppmpmm := by
  intro i hi
  have h : i < 2 := hi
  interval_cases i
  · exact S.area_record (recordsRootpmmppmpm_sound S (scope_sound (earlier := pathRootpmmppmpm) (later := pathRootpmmppmpmm) (by decide +kernel) hp)) 70
  · exact S.area_record (recordsRootpmmppmpm_sound S (scope_sound (earlier := pathRootpmmppmpm) (later := pathRootpmmppmpmm) (by decide +kernel) hp)) 40

def stepsRootpmmppmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [24,5,8],⟨23,true,(18629/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [44,24,8],⟨26,false,(288361/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [25,0,12,6,44],⟨128,true,(36637/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [24,4,27,58,53],⟨26,true,(24959/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [24,13,27,12,53],⟨126,true,(65963/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [24,1,12,8,44],⟨136,true,(183327/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,5⟩)) [62,10,19,61,41],⟨256,true,(5359/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [62,9,21,58,15,8,40],⟨267,true,(21253/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,15,11,12,9,14,39],⟨357,true,(2107/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [24,61,8],⟨23,true,(43559/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [66,7,11],⟨37,true,(20053/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [65,15,21],⟨126,true,(44503/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,64,34],⟨235,true,(12799/40000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [23],⟨124,false,(721/1000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [47,24,63,69,14,70],⟨256,true,(140343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,2,false⟩) [53,31,27,24,67,4],⟨26,true,(265317/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,1,4,false⟩) [53,31,27,24,71,49],⟨146,false,(437459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [24,73,8],⟨23,true,(451317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,72,34],⟨235,true,(326343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,18,16,17,71],⟨139,true,(13853/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [24,4,27,75,53],⟨26,true,(269243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [23,14,76,13,47],⟨245,true,(264151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,5,6⟩)) [76,27,24,79,53],⟨256,true,(18423/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,4⟩)) [23,1,17,75,47],⟨34,true,(324067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [33,1,77,81,46],⟨134,true,(130877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [69,68,21,75,15,8,40],⟨267,true,(188759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,15,11,12,68,14,39],⟨357,true,(135081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,9))) [77,1,43],⟨39,true,(305867/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [24,78,8],⟨23,true,(455243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [84,7,11],⟨37,true,(321081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,9))) [71,16,51],⟨249,false,(581847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [83,15,21],⟨126,true,(374759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,80,34],⟨235,true,(41673/125000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [89,48],⟨269,true,(199617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [82],⟨123,false,(869123/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [44,24,8,78,85,26],⟨369,true,(6209/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [92,24,63,89,92],⟨126,false,(148199/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [92,24,63,89,14,90],⟨256,true,(153703/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [94,83,21,15,40,86,8],⟨37,false,(64163/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [94,83,21,15,92,54],⟨237,false,(621547/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,2,false⟩) [53,31,27,24,86,4],⟨26,true,(135111/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [24,98,8],⟨23,true,(228111/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,95,34],⟨235,true,(339703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [24,91,93],⟨239,true,(416797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,18,16,82,71],⟨139,true,(140161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [24,4,27,99,53],⟨26,true,(270467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [100,89,24,14,92],⟨256,true,(39107/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [101,8,24,85,44],⟨369,true,(12541/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [23,18,33,13,88],⟨134,true,(72437/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [89,87,21,99,15,8,40],⟨267,true,(24533/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,15,11,12,87,14,39],⟨357,true,(13511/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,9))) [102,1,43],⟨39,true,(122673/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [24,103,8],⟨23,true,(456467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [108,7,11],⟨37,true,(32111/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [107,15,21],⟨126,true,(47783/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,104,34],⟨235,true,(85607/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [24,91,105],⟨239,true,(418027/1000000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [112,48],⟨269,true,(101807/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [106],⟨123,false,(427563/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,4,true⟩) [44,24,8,103,2,13,106],⟨146,true,(61993/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [44,24,8,103,109,114],⟨369,true,(125759/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [96,108,11,7,44,97],⟨235,false,(119791/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [116,24,63,112,116],⟨126,false,(578799/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,112,14,113],⟨256,true,(40797/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [120,107,21,15,40,110,8],⟨37,false,(504401/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [120,107,21,15,116,54],⟨237,false,(606061/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,2,false⟩) [53,31,27,24,110,4],⟨26,true,(4227/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [119,34,121,24,116,14],⟨126,false,(115027/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [24,124,8],⟨23,true,(28533/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,121,34],⟨235,true,(87297/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [24,115,118],⟨239,true,(422373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,18,16,106,71],⟨139,true,(72789/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [24,4,27,126,53],⟨26,true,(270543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [127,112,24,14,116],⟨256,true,(16621/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [128,8,24,109,44],⟨369,true,(126289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [112,111,21,126,15,8,40],⟨267,true,(199069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,15,11,12,111,14,39],⟨357,true,(135113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,9))) [129,1,43],⟨39,true,(309391/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [24,130,8],⟨23,true,(456543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [134,7,11],⟨37,true,(321113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [133,15,21],⟨126,true,(385069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,131,34],⟨235,true,(35221/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [24,115,132],⟨239,true,(422903/1000000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [138,48],⟨269,true,(51277/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [44,24,8,130,135,140],⟨369,true,(63507/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [122,134,11,7,44,123],⟨235,false,(593209/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,138,14,139],⟨256,true,(42179/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [125,133,21,15,40,136,8],⟨37,false,(251019/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [125,133,21,15,116,54],⟨237,false,(24179/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,2,false⟩) [53,31,27,24,136,4],⟨26,true,(270547/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [143,34,144,24,116,14],⟨126,false,(572423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [24,147,8],⟨23,true,(456547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,144,34],⟨235,true,(88679/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [24,141,142],⟨239,true,(212561/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [24,4,27,149,53],⟨26,true,(67637/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [150,138,24,14,116],⟨256,true,(33969/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [151,8,24,135,44],⟨369,true,(25457/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [138,137,21,149,15,8,40],⟨267,true,(200103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,15,11,12,137,14,39],⟨357,true,(67557/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [24,152,8],⟨23,true,(114137/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [156,7,11],⟨37,true,(160557/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [155,15,21],⟨126,true,(386103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,153,34],⟨235,true,(71169/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [24,141,154],⟨239,true,(425393/1000000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [159,48],⟨269,true,(205659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [44,24,8,152,135,161],⟨369,true,(63659/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [145,156,11,7,44,146],⟨235,false,(592117/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,159,14,160],⟨256,true,(170783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [148,155,21,15,40,157,8],⟨37,false,(250139/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [148,155,21,15,116,54],⟨237,false,(603287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [164,34,165,24,116,14],⟨126,false,(571901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,165,34],⟨235,true,(356783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [24,162,163],⟨239,true,(425977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [169,159,24,14,116],⟨256,true,(171207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [170,8,24,135,44],⟨369,true,(127389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [159,158,21,157,15,8,40],⟨267,true,(50121/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [173,15,21],⟨126,true,(96621/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,171,34],⟨235,true,(357207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [24,162,172],⟨239,true,(6657/15625)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [174,48],⟨269,true,(102931/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [44,24,8,152,135,176],⟨369,true,(63699/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [166,156,11,7,44,167],⟨235,false,(9239/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,174,14,175],⟨256,true,(85779/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [168,173,21,15,40,157,8],⟨37,false,(499937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [168,173,21,15,116,54],⟨237,false,(603057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [179,34,180,24,116,14],⟨126,false,(142877/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,180,34],⟨235,true,(178779/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [24,177,178],⟨239,true,(21313/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [184,174,24,14,116],⟨256,true,(42929/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [185,8,24,135,44],⟨369,true,(127423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [174,158,21,157,15,8,40],⟨267,true,(12539/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [188,15,21],⟨126,true,(6041/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,186,34],⟨235,true,(89429/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [24,177,187],⟨239,true,(85257/200000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [189,48],⟨269,true,(205937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [44,24,8,152,135,191],⟨369,true,(63713/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [181,156,11,7,44,182],⟨235,false,(18473/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,189,14,190],⟨256,true,(85923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [183,188,21,15,40,157,8],⟨37,false,(499681/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [183,188,21,15,116,54],⟨237,false,(150721/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [194,34,195,24,116,14],⟨126,false,(571431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,195,34],⟨235,true,(178923/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [24,192,193],⟨239,true,(426363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [199,189,24,14,116],⟨256,true,(34381/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [200,8,24,135,44],⟨369,true,(31859/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [189,158,21,157,15,8,40],⟨267,true,(50169/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [203,15,21],⟨126,true,(96669/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,201,34],⟨235,true,(71581/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [24,192,202],⟨239,true,(426373/1000000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [204,48],⟨269,true,(51491/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [44,24,8,152,135,206],⟨369,true,(127437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [196,156,11,7,44,197],⟨235,false,(73877/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,204,14,205],⟨256,true,(171953/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [198,203,21,15,40,157,8],⟨37,false,(49963/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [198,203,21,15,116,54],⟨237,false,(12057/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [209,34,210,24,116,14],⟨126,false,(285687/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,210,34],⟨235,true,(357953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [24,207,208],⟨239,true,(426401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [214,204,24,14,116],⟨256,true,(6879/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [215,8,24,135,44],⟨369,true,(127441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [204,158,21,157,15,8,40],⟨267,true,(40139/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [218,15,21],⟨126,true,(77339/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,216,34],⟨235,true,(14319/40000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [219,48],⟨269,true,(8239/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [211,156,11,7,44,212],⟨235,false,(36937/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,219,14,220],⟨256,true,(171993/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [213,218,21,15,40,157,8],⟨37,false,(499593/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [213,218,21,15,116,54],⟨237,false,(24113/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [222,34,223,24,116,14],⟨126,false,(285681/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,223,34],⟨235,true,(357993/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [24,221,217],⟨239,true,(26651/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [15,3,21,0,226],⟨17,true,(19563/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,7⟩)) [63,229,21,1,41],⟨137,true,(29691/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [227,219,24,14,116],⟨256,true,(172001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [228,8,24,135,44],⟨369,true,(63721/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [219,158,21,157,15,8,40],⟨267,true,(100351/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [233,15,21],⟨126,true,(193351/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [156,230,20],⟨135,true,(376569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,231,34],⟨235,true,(358001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [24,221,232],⟨239,true,(426417/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [44,24,8,152,135,237],⟨369,true,(127443/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [224,156,11,7,44,225],⟨235,false,(23639/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,234,14,236],⟨256,true,(21501/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [226,233,21,15,40,157,8],⟨37,false,(99917/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [226,233,21,15,116,54],⟨237,false,(602819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [239,34,240,24,116,14],⟨126,false,(285677/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,240,34],⟨235,true,(44751/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [7,229,1,11,241],⟨15,true,(187113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [15,3,21,0,243],⟨17,true,(195633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [13,21,15,117,243],⟨147,true,(28497/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [244,234,24,14,116],⟨256,true,(172011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [234,158,21,157,15,8,40],⟨267,true,(3136/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [249,15,21],⟨126,true,(24169/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,248,34],⟨235,true,(358011/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,2,false⟩) [40,235,7,245,0,157],⟨25,true,(151899/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [241,156,11,7,44,242],⟨235,false,(590971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,250,14,251],⟨256,true,(172013/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [243,249,21,15,40,157,8],⟨37,false,(24979/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [243,249,21,15,116,54],⟨237,false,(9419/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [253,34,254,24,116,14],⟨126,false,(71419/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [28,252,11],⟨27,true,(337899/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,254,34],⟨235,true,(358013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [7,246,1,11,255],⟨15,true,(46779/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [15,3,21,0,257],⟨17,true,(97817/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,7⟩)) [63,261,21,1,41],⟨137,true,(18557/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,6⟩)) [259,250,24,14,116],⟨256,true,(86007/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [250,158,21,157,15,8,40],⟨267,true,(40141/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 7)) [157,38,158,29,258,36,256],⟨68,true,(21513/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [7,40,260],⟨135,false,(593223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [21,261,41],⟨67,false,(115019/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [36,8,265],⟨38,true,(44763/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [264,15,21],⟨126,true,(77341/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [156,262,20],⟨135,true,(37657/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [24,263,34],⟨235,true,(179007/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [24,264,35],⟨237,true,(77341/200000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [269,48],⟨269,true,(10299/50000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [272,53],⟨247,true,(245857/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,2,false⟩) [40,270,7,260,0,157],⟨25,true,(151901/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,6,false⟩) [40,270,7,260,3,8],⟨56,true,(23457/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,1,false⟩) [41,19,276,260,41],⟨15,false,(187941/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,2,false⟩) [255,156,11,7,39,12,15],⟨125,false,(166123/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [255,156,11,7,44,256],⟨235,false,(590969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [116,24,63,269,116],⟨136,false,(375421/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [116,24,63,269,14,271],⟨256,true,(34403/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [257,264,21,15,40,157,8],⟨37,false,(499579/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,2,3,true⟩) [257,264,21,15,116,54],⟨237,false,(120563/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,6,false⟩) [257,264,21,15,280,24],⟨367,false,(59517/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [279,34,281,24,116,14],⟨126,false,(571351/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [279,34,281,24,278,266],⟨156,false,(458799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,276,37],⟨67,true,(69957/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [24,281,34],⟨235,true,(71603/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,8))) [268,1,42],⟨138,true,(294287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [21,41,287],⟨17,false,(187941/500000)⟩⟩,
   ⟨.support (.pentagon (8,3,4,9,1) true) [289,52],⟨389,true,(161609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [282,156,11,7,44,283],⟨235,false,(73871/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [285,264,21,15,39,59],⟨27,false,(76037/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,3,true⟩) [285,264,21,15,40,157,8],⟨37,false,(249789/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,8,false⟩) [285,264,21,15,50,55,57],⟨378,false,(589353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [294,156,11],⟨35,false,(33933/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,2,false⟩) [294,156,11,7,39,12,15],⟨125,false,(83061/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,3,8,false⟩) [294,156,11,7,45,295],⟨358,false,(295529/500000)⟩⟩]

def recordsRootpmmppmpmm : Array Endpoint := recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 241

private theorem areaRootpmmppmpmmSlice0 :
    runArea tableRootpmmppmpmm (seedRecords seedsRootpmmppmpmm) ((stepsRootpmmppmpmm.drop 0).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 20) := by decide +kernel

private theorem areaRootpmmppmpmmSlice1 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 20) ((stepsRootpmmppmpmm.drop 20).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 40) := by decide +kernel

private theorem areaRootpmmppmpmmSlice2 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 40) ((stepsRootpmmppmpmm.drop 40).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 60) := by decide +kernel

private theorem areaRootpmmppmpmmSlice3 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 60) ((stepsRootpmmppmpmm.drop 60).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 80) := by decide +kernel

private theorem areaRootpmmppmpmmSlice4 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 80) ((stepsRootpmmppmpmm.drop 80).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 100) := by decide +kernel

private theorem areaRootpmmppmpmmSlice5 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 100) ((stepsRootpmmppmpmm.drop 100).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 120) := by decide +kernel

private theorem areaRootpmmppmpmmSlice6 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 120) ((stepsRootpmmppmpmm.drop 120).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 140) := by decide +kernel

private theorem areaRootpmmppmpmmSlice7 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 140) ((stepsRootpmmppmpmm.drop 140).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 160) := by decide +kernel

private theorem areaRootpmmppmpmmSlice8 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 160) ((stepsRootpmmppmpmm.drop 160).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 180) := by decide +kernel

private theorem areaRootpmmppmpmmSlice9 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 180) ((stepsRootpmmppmpmm.drop 180).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 200) := by decide +kernel

private theorem areaRootpmmppmpmmSlice10 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 200) ((stepsRootpmmppmpmm.drop 200).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 220) := by decide +kernel

private theorem areaRootpmmppmpmmSlice11 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 220) ((stepsRootpmmppmpmm.drop 220).take 20) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 240) := by decide +kernel

private theorem areaRootpmmppmpmmSlice12 :
    runArea tableRootpmmppmpmm (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 240) ((stepsRootpmmppmpmm.drop 240).take 1) =
      some (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 241) := by decide +kernel

theorem recordsRootpmmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmm) : RecordsHold A recordsRootpmmppmpmm := by
  have hsigns := signsRootpmmppmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmpmm_sound S hp) (ancestorsRootpmmppmpmm_sound S hp) seedsRootpmmppmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 20) :=
    S.run_area hsigns hbase areaRootpmmppmpmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 40) :=
    S.run_area hsigns h0 areaRootpmmppmpmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 60) :=
    S.run_area hsigns h1 areaRootpmmppmpmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 80) :=
    S.run_area hsigns h2 areaRootpmmppmpmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 100) :=
    S.run_area hsigns h3 areaRootpmmppmpmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 120) :=
    S.run_area hsigns h4 areaRootpmmppmpmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 140) :=
    S.run_area hsigns h5 areaRootpmmppmpmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 160) :=
    S.run_area hsigns h6 areaRootpmmppmpmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 180) :=
    S.run_area hsigns h7 areaRootpmmppmpmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 200) :=
    S.run_area hsigns h8 areaRootpmmppmpmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 220) :=
    S.run_area hsigns h9 areaRootpmmppmpmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 240) :=
    S.run_area hsigns h10 areaRootpmmppmpmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmppmpmm stepsRootpmmppmpmm 241) :=
    S.run_area hsigns h11 areaRootpmmppmpmmSlice12
  exact h12

def factorsRootpmmppmpmm : List PhysicalFactor := [
   ⟨.quadArea (3,1,0,6) false (.original (.scalar 40)) [5,7] 1 63 8 3,[((-32271/500000),[]),((-29183/1000000),[0]),((29183/1000000),[0,6]),((873339/1000000),[2,6]),((-873339/1000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),5,0,3,false⟩,40,270,260,7,0,0,1⟩,[((-93/1000),[0]),((-873339/1000000),[2,4]),((873339/1000000),[5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),7,0,5,false⟩,40,262,261,158,0,296,260⟩,[((1412528991/25000000000),[]),((-160557/500000),[0,4]),((-97817/500000),[2,4]),((873339/1000000),[4,9]),((97817/500000),[5]),((-873339/1000000),[5,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),5,0,1,false⟩,41,19,260,276,0,41,0⟩,[((5653208100424173423201/40000000000000000000000),[]),((-149741831601/200000000000),[0,4]),((46779/250000),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),5,3,8,true⟩,41,19,260,276,268,36,289⟩,[((-3511031938893/200000000000000),[]),((-23457/250000),[0]),((23457/250000),[0,10]),((-149741831601/200000000000),[2,4]),((46779/250000),[2,6]),((37753031601/200000000000),[2,10]),((149741831601/200000000000),[4,11]),((149741831601/200000000000),[5]),((-149741831601/200000000000),[5,10]),((-46779/250000),[6,11]),((-46779/250000),[7]),((46779/250000),[7,10]),((-37753031601/200000000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,0,1,false⟩,41,21,261,287,0,41,0⟩,[((5398107916108709823201/40000000000000000000000),[]),((97817/500000),[0,6]),((-149741831601/200000000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,3,true⟩,41,21,261,287,1,63,0⟩,[((92015031601/200000000000),[0]),((97817/500000),[0,6]),((-149741831601/200000000000),[0,8]),((-97817/500000),[2,6]),((149741831601/200000000000),[2,8]),((97817/500000),[7]),((-149741831601/200000000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,41,21,261,287,3,0,0⟩,[((131141831601/200000000000),[0,6]),((-149741831601/200000000000),[0,8]),((-149741831601/200000000000),[6,9]),((149741831601/200000000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,3,8,true⟩,41,21,261,287,268,36,289⟩,[((-3352597138893/200000000000000),[]),((-69957/250000),[0]),((69957/250000),[0,10]),((97817/500000),[2,6]),((-149741831601/200000000000),[2,8]),((36049431601/200000000000),[2,10]),((-97817/500000),[6,11]),((-97817/500000),[7]),((97817/500000),[7,10]),((149741831601/200000000000),[8,11]),((149741831601/200000000000),[9]),((-149741831601/200000000000),[9,10]),((-36049431601/200000000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,1,3,true⟩,44,24,8,152,1,12,0⟩,[((576721008921/1000000000000),[0]),((93/1000),[0,1]),((-762721008921/1000000000000),[0,6]),((-93/1000),[1,2]),((762721008921/1000000000000),[2,6]),((-762721008921/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,2,7),5,1,7,true⟩,293,28,11,275,261,15,0⟩,[((93/1000),[0,1]),((-76037/125000),[0,4]),((52787/125000),[0,8]),((-93/1000),[1,9]),((76037/125000),[4,9]),((-76037/125000),[5,8])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,294,156,11,7,0,1,261⟩,[((-93/1000),[0]),((249789/500000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,2,7,true⟩,294,156,11,7,293,272,0⟩,[((424058349/3906250000),[]),((-93/1000),[1,2]),((249789/500000),[1,5]),((-33933/125000),[1,9]),((93/1000),[2,8]),((249789/500000),[4,9]),((-249789/500000),[5,8]),((-93/1000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,3,6,true⟩,294,156,11,7,8,0,35⟩,[((-249789/500000),[2,4]),((33933/125000),[2,6]),((93/1000),[2,8]),((249789/500000),[4,7]),((249789/500000),[5]),((-249789/500000),[5,6]),((93/1000),[6,9]),((-33933/125000),[7]),((-93/1000),[7,8]),((-93/1000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,7),5,3,7,true⟩,267,37,11,276,294,284,0⟩,[((5627995959/62500000000),[]),((-115019/250000),[2,4]),((93/1000),[2,6]),((68519/250000),[2,8]),((115019/250000),[4,9]),((115019/250000),[5]),((-115019/250000),[5,8]),((-93/1000),[6,9]),((-93/1000),[7]),((93/1000),[7,8]),((-68519/250000),[9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,2,3,false⟩,116,24,63,269,12,0,0⟩,[((-93/1000),[0]),((93/1000),[0,1]),((381063/500000),[1,2]),((-427563/500000),[1,7]),((-427563/500000),[2,6]),((427563/500000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,2,8,false⟩,116,24,63,269,60,0,25⟩,[((93/1000),[0,1]),((-93/1000),[0,10]),((77341/200000),[1,2]),((-427563/500000),[1,7]),((375421/1000000),[1,11]),((-77341/200000),[2,10]),((-427563/500000),[6,11]),((427563/500000),[7,10]),((77341/200000),[11])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,2,5,true⟩,116,272,262,15,14,0,288⟩,[((-77341/200000),[0,1]),((77341/200000),[0,4]),((-93/1000),[1,2]),((-375421/1000000),[1,5]),((427563/500000),[1,9]),((93/1000),[2,4]),((-427563/500000),[4,9]),((-93/1000),[5]),((427563/500000),[5,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,1,2,false⟩,71,274,247,15,0,0,13⟩,[((-157/250),[0,1]),((-93/1000),[0,3]),((721/1000),[0,8]),((-93/1000),[1]),((721/1000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,6),7,0,1,true⟩,285,264,21,15,0,0,3⟩,[((-93/1000),[0,1]),((-93/1000),[0,6]),((571351/1000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,6),7,1,3,true⟩,285,264,21,15,0,12,63⟩,[((385351/1000000),[0]),((93/1000),[0,1]),((93/1000),[0,6]),((-571351/1000000),[0,8]),((-93/1000),[1,2]),((-93/1000),[2,6]),((571351/1000000),[2,8]),((93/1000),[7]),((-571351/1000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,6),7,1,6,true⟩,285,264,21,15,0,269,0⟩,[((93/1000),[0,1]),((478351/1000000),[0,6]),((-571351/1000000),[0,8]),((-93/1000),[1,7]),((-571351/1000000),[6,9]),((571351/1000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(1,5,6),7,1,2,false⟩,286,37,21,20,0,297,269⟩,[((14934284739/250000000000),[]),((-272799/1000000),[0,1]),((-93/1000),[0,4]),((-93/1000),[0,6]),((458799/1000000),[0,8]),((-93/1000),[1,5]),((-93/1000),[1,7]),((458799/1000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,4),6,0,2,false⟩,53,31,27,24,0,157,4⟩,[((-93/1000),[1]),((-93/1000),[1,2]),((186301/500000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(2,3,4),6,3,8,true⟩,53,31,27,24,25,0,32⟩,[((-93/1000),[]),((93/1000),[1,2]),((-93/1000),[1,11]),((93/1000),[2,3]),((-186301/500000),[2,6]),((93301/500000),[2,10]),((-93/1000),[3,11]),((186301/500000),[6,11]),((186301/500000),[7]),((-186301/500000),[7,10]),((93/1000),[10]),((-93301/500000),[11])]⟩,
   ⟨.barycentric ⟨⟨(2,3,5),6,2,7,false⟩,292,34,281,24,0,283,28⟩,[((28085512539/200000000000),[]),((34403/200000),[1,2]),((93/1000),[1,5]),((-73871/125000),[1,7]),((325953/1000000),[1,9]),((-34403/200000),[2,8]),((93/1000),[4,9]),((-93/1000),[5,8]),((-73871/125000),[6,9]),((73871/125000),[7,8]),((34403/200000),[9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,3,8,true⟩,56,238,273,24,25,0,291⟩,[((127443/1000000),[1,2]),((-127443/1000000),[1,11]),((-159801080011/200000000000),[2,6]),((115712480011/200000000000),[2,10]),((93/1000),[2,12]),((159801080011/200000000000),[6,11]),((159801080011/200000000000),[7]),((-159801080011/200000000000),[7,10]),((93/1000),[10,13]),((-115712480011/200000000000),[11]),((-93/1000),[11,12]),((-93/1000),[13])]⟩,
   ⟨.endpoint (1,2,4) true 71,[((721/1000),[]),(1,[0,1]),((-1),[0,3]),((-1),[1])]⟩,
   ⟨.endpoint (1,4,6) false 74,[((437459/1000000),[]),((-1),[0,3]),(1,[0,6]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (0,1,7) false 290,[((187941/500000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 277,[((187941/500000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.anchorQuad false) true,[(1,[0,1]),((-1),[0,3]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,4) true 23,[((721/1000),[]),((-1),[1]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.endpoint (2,3,6) true 24,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 30,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,8) false 29,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,9) true 33,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 31,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,6) true 34,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 36,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,3) true 12,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,7) true 15,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,9) true 16,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,5) false 270,[((-37657/100000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 63,[((-183327/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 18,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 22,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,6) true 19,[((-279/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 21,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,6) true 152,[((-67637/250000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,7) true 158,[((-160557/500000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 7,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) false 8,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,7) false 261,[((-97817/500000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 260,[((-46779/250000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 3,[((-347/500),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 11,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,6) false 276,[((-23457/250000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 287,[((-69957/250000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,6,3,7) [5] false) true,[((-449/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[7]),(1,[9])]⟩,
   ⟨.relation (.quad (1,5,2,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[1,5]),(1,[1,13])]⟩,
   ⟨.relation (.quad (2,8,3,4) [6] false) true,[((551/1000),[]),((-1),[1]),(1,[1,11]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.spread (0,2,3,7) 5 6 0 3 false (1457/250),[((-135501/250000),[]),(1,[1,2]),(1,[2,4]),((-1),[2,6]),((-1),[2,8]),((-1),[5]),(1,[7]),(1,[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (7,0,6,3) [5] true (.standard 0),(0,3,7),(0,6,7),(3,6,7),true,true,false,(2697/5000),158,267⟩,[((-18467105583/125000000000),[]),((2697/5000),[2,6]),((-115019/250000),[2,8]),((-109143/500000),[6,9]),((-2697/5000),[7]),((109143/500000),[7,8]),((115019/250000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,5,2,8) [6] true (.standard 0),(3,5,8),(2,3,5),(2,3,8),true,true,false,(2697/5000),298,288⟩,[((-21160762987/100000000000),[]),((25829/500000),[1,2]),((-295529/500000),[1,5]),((2697/5000),[1,11]),((-409673/1000000),[2,4]),((71603/200000),[2,10]),((-36277/200000),[4,11]),((409673/1000000),[5]),((36277/200000),[5,10]),((-71603/200000),[11])]⟩]

def polynomialsRootpmmppmpmm : List Polynomial := factorsRootpmmppmpmm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmm) : ∀ p ∈ polynomialsRootpmmppmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmpmm_sound S hp) (signsRootpmmppmpmm_sound S hp) (recordsRootpmmppmpmm_sound S hp)
  decide +kernel

def midRootpmmppmpmm : Box := [((404761/500000),(873339/1000000)),((313699/500000),(873339/1000000)),((18359/31250),(873339/1000000)),((313699/500000),(873339/1000000)),((181739/1000000),(118037/250000)),((199769/1000000),(509787/1000000)),((794651/1000000),(171459/200000)),((74347/250000),(693549/1000000)),((3022/15625),(118037/250000)),((432551/1000000),(724307/1000000)),((787169/1000000),1),((53241/500000),(105113/250000)),((139153/1000000),(192547/500000)),((18927/20000),1)]

def boxRootpmmppmpmm : Box := [((410627/500000),(835207/1000000)),((376463/500000),(803937/1000000)),((157831/200000),(835207/1000000)),((134053/200000),(90543/125000)),((240611/1000000),(383121/1000000)),((69333/250000),(105117/250000)),((830931/1000000),(842133/1000000)),((285787/500000),(61339/100000)),((257807/1000000),(101459/250000)),((53013/100000),(658697/1000000)),((945921/1000000),1),((114557/1000000),(59473/200000)),((16019/100000),(214459/1000000)),((986343/1000000),1)]

def cutsRootpmmppmpmm : List Cut := [
   ⟨32,3,false,(196681/250000)⟩,
   ⟨27,3,false,(29721/40000)⟩,
   ⟨36,2,false,(34753/40000)⟩,
   ⟨45,0,false,(422997/500000)⟩,
   ⟨45,12,false,(12739/50000)⟩,
   ⟨45,13,true,(485179/500000)⟩,
   ⟨55,4,true,(110589/500000)⟩,
   ⟨30,4,false,(232163/500000)⟩,
   ⟨50,7,true,(61957/200000)⟩,
   ⟨39,11,false,(207969/500000)⟩,
   ⟨37,7,false,(691523/1000000)⟩,
   ⟨56,6,true,(51271/62500)⟩,
   ⟨28,7,true,(3501/10000)⟩,
   ⟨33,7,true,(370671/1000000)⟩,
   ⟨54,8,true,(231247/1000000)⟩,
   ⟨29,8,false,(232163/500000)⟩,
   ⟨44,7,false,(2132/3125)⟩,
   ⟨52,5,true,(222939/1000000)⟩,
   ⟨48,9,false,(693343/1000000)⟩,
   ⟨51,9,true,(57121/125000)⟩,
   ⟨43,5,false,(240013/500000)⟩,
   ⟨47,5,false,(95661/200000)⟩,
   ⟨53,7,false,(2037/3125)⟩,
   ⟨62,2,false,(422997/500000)⟩,
   ⟨61,1,false,(422997/500000)⟩,
   ⟨0,7,false,(40469/62500)⟩,
   ⟨3,4,false,(89487/200000)⟩,
   ⟨5,8,false,(223333/500000)⟩,
   ⟨6,9,false,(344523/500000)⟩,
   ⟨7,9,false,(68737/100000)⟩,
   ⟨9,7,false,(640587/1000000)⟩,
   ⟨11,4,true,(45841/200000)⟩,
   ⟨19,8,true,(4713/20000)⟩,
   ⟨20,9,false,(685609/1000000)⟩,
   ⟨21,9,false,(684823/1000000)⟩,
   ⟨23,7,true,(39623/100000)⟩,
   ⟨49,11,true,(109929/1000000)⟩,
   ⟨40,2,true,(603733/1000000)⟩,
   ⟨42,12,true,(36397/250000)⟩,
   ⟨45,0,false,(52771/62500)⟩,
   ⟨45,3,true,(633833/1000000)⟩,
   ⟨45,13,true,(121501/125000)⟩,
   ⟨35,10,true,(402843/500000)⟩,
   ⟨39,11,false,(164181/500000)⟩,
   ⟨56,6,true,(821947/1000000)⟩,
   ⟨33,7,true,(14743/31250)⟩,
   ⟨44,2,true,(61411/100000)⟩,
   ⟨52,5,true,(233757/1000000)⟩,
   ⟨58,5,true,(235579/1000000)⟩,
   ⟨48,9,false,(13597/20000)⟩,
   ⟨51,9,true,(465829/1000000)⟩,
   ⟨43,5,false,(117127/250000)⟩,
   ⟨47,5,false,(23221/50000)⟩,
   ⟨53,2,true,(164697/250000)⟩,
   ⟨53,7,false,(632267/1000000)⟩,
   ⟨62,2,false,(52771/62500)⟩,
   ⟨60,1,true,(633833/1000000)⟩,
   ⟨61,1,false,(52771/62500)⟩,
   ⟨65,1,false,(421449/500000)⟩,
   ⟨1,5,true,(237201/1000000)⟩,
   ⟨11,4,true,(9201/40000)⟩,
   ⟨19,8,true,(1481/6250)⟩,
   ⟨20,9,false,(135953/200000)⟩,
   ⟨49,11,true,(110333/1000000)⟩,
   ⟨27,3,false,(741511/1000000)⟩,
   ⟨42,12,true,(36579/250000)⟩,
   ⟨45,0,false,(843749/1000000)⟩,
   ⟨45,3,true,(634561/1000000)⟩,
   ⟨45,12,false,(126633/500000)⟩,
   ⟨45,13,true,(486263/500000)⟩,
   ⟨35,10,true,(813749/1000000)⟩,
   ⟨39,10,true,(205567/250000)⟩,
   ⟨39,11,false,(16101/50000)⟩,
   ⟨56,6,true,(822519/1000000)⟩,
   ⟨33,6,false,(213127/250000)⟩,
   ⟨33,7,true,(241223/500000)⟩,
   ⟨52,5,true,(244537/1000000)⟩,
   ⟨48,9,false,(675877/1000000)⟩,
   ⟨51,9,true,(23861/50000)⟩,
   ⟨47,5,false,(459417/1000000)⟩,
   ⟨53,2,true,(675003/1000000)⟩,
   ⟨53,7,false,(156701/250000)⟩,
   ⟨62,2,false,(843749/1000000)⟩,
   ⟨60,1,true,(634561/1000000)⟩,
   ⟨65,1,false,(168379/200000)⟩,
   ⟨3,4,false,(446239/1000000)⟩,
   ⟨4,4,false,(44481/100000)⟩,
   ⟨5,8,false,(89083/200000)⟩,
   ⟨11,4,true,(57567/250000)⟩,
   ⟨19,8,true,(237171/1000000)⟩,
   ⟨49,11,true,(22093/200000)⟩,
   ⟨27,3,false,(741339/1000000)⟩,
   ⟨42,12,true,(18319/125000)⟩,
   ⟨45,0,false,(421821/500000)⟩,
   ⟨45,3,true,(634797/1000000)⟩,
   ⟨45,12,false,(126547/500000)⟩,
   ⟨45,13,true,(7781/8000)⟩,
   ⟨39,10,true,(414393/500000)⟩,
   ⟨39,11,false,(1279/4000)⟩,
   ⟨56,0,true,(203517/250000)⟩,
   ⟨56,6,true,(822623/1000000)⟩,
   ⟨33,6,false,(425467/500000)⟩,
   ⟨33,7,true,(485369/1000000)⟩,
   ⟨52,5,true,(248431/1000000)⟩,
   ⟨48,9,false,(336957/500000)⟩,
   ⟨51,9,true,(96241/200000)⟩,
   ⟨47,5,false,(45709/100000)⟩,
   ⟨53,2,true,(679687/1000000)⟩,
   ⟨53,7,false,(24999/40000)⟩,
   ⟨62,2,false,(421821/500000)⟩,
   ⟨60,1,true,(634797/1000000)⟩,
   ⟨65,1,false,(210401/250000)⟩,
   ⟨3,4,false,(444543/1000000)⟩,
   ⟨4,4,false,(110591/250000)⟩,
   ⟨5,8,false,(443761/1000000)⟩,
   ⟨11,4,true,(57577/250000)⟩,
   ⟨19,8,true,(237227/1000000)⟩,
   ⟨49,11,true,(110503/1000000)⟩,
   ⟨27,3,false,(740689/1000000)⟩,
   ⟨42,12,true,(75251/500000)⟩,
   ⟨45,0,false,(842423/1000000)⟩,
   ⟨45,3,true,(162671/250000)⟩,
   ⟨45,12,false,(240507/1000000)⟩,
   ⟨45,13,true,(488703/500000)⟩,
   ⟨39,10,true,(4153/5000)⟩,
   ⟨39,11,false,(39917/125000)⟩,
   ⟨56,0,true,(407787/500000)⟩,
   ⟨56,6,true,(411907/500000)⟩,
   ⟨33,6,false,(850423/1000000)⟩,
   ⟨33,7,true,(492383/1000000)⟩,
   ⟨52,5,true,(249537/1000000)⟩,
   ⟨48,9,false,(672409/1000000)⟩,
   ⟨51,9,true,(241177/500000)⟩,
   ⟨47,5,false,(455463/1000000)⟩,
   ⟨53,2,true,(688343/1000000)⟩,
   ⟨53,7,false,(624453/1000000)⟩,
   ⟨62,2,false,(842423/1000000)⟩,
   ⟨60,1,true,(162671/250000)⟩,
   ⟨65,1,false,(16521/20000)⟩,
   ⟨4,4,false,(440689/1000000)⟩,
   ⟨5,8,false,(221609/500000)⟩,
   ⟨11,4,true,(115159/500000)⟩,
   ⟨19,8,true,(240007/1000000)⟩,
   ⟨49,11,true,(112583/1000000)⟩,
   ⟨27,3,false,(736901/1000000)⟩,
   ⟨42,12,true,(31059/200000)⟩,
   ⟨45,0,false,(420049/500000)⟩,
   ⟨45,3,true,(329781/500000)⟩,
   ⟨45,12,false,(116317/500000)⟩,
   ⟨45,13,true,(245161/250000)⟩,
   ⟨35,10,true,(207707/250000)⟩,
   ⟨39,10,true,(836731/1000000)⟩,
   ⟨39,11,false,(78643/250000)⟩,
   ⟨56,0,true,(12751/15625)⟩,
   ⟨56,6,true,(413047/500000)⟩,
   ⟨33,6,false,(212187/250000)⟩,
   ⟨33,7,true,(53481/100000)⟩,
   ⟨44,2,true,(346231/500000)⟩,
   ⟨52,5,true,(126243/500000)⟩,
   ⟨58,5,true,(10227/40000)⟩,
   ⟨48,9,false,(334773/500000)⟩,
   ⟨51,9,true,(487309/1000000)⟩,
   ⟨47,5,false,(452861/1000000)⟩,
   ⟨53,2,true,(739689/1000000)⟩,
   ⟨53,7,false,(124401/200000)⟩,
   ⟨62,2,false,(420049/500000)⟩,
   ⟨60,1,true,(329781/500000)⟩,
   ⟨64,4,false,(217933/500000)⟩,
   ⟨65,1,false,(816323/1000000)⟩,
   ⟨1,5,true,(16079/62500)⟩,
   ⟨4,4,false,(17391/40000)⟩,
   ⟨5,8,false,(55331/125000)⟩,
   ⟨8,8,false,(438981/1000000)⟩,
   ⟨11,4,true,(57709/250000)⟩,
   ⟨19,8,true,(241823/1000000)⟩,
   ⟨49,11,true,(4557/40000)⟩,
   ⟨27,3,false,(11482/15625)⟩,
   ⟨42,12,true,(15789/100000)⟩,
   ⟨45,0,false,(83881/100000)⟩,
   ⟨45,3,true,(1327/2000)⟩,
   ⟨45,12,false,(114619/500000)⟩,
   ⟨45,13,true,(982141/1000000)⟩,
   ⟨35,10,true,(41979/50000)⟩,
   ⟨39,10,true,(847377/1000000)⟩,
   ⟨39,11,false,(305327/1000000)⟩,
   ⟨56,0,true,(408837/500000)⟩,
   ⟨56,6,true,(413681/500000)⟩,
   ⟨33,1,true,(141031/200000)⟩,
   ⟨33,6,false,(845049/1000000)⟩,
   ⟨33,7,true,(275389/500000)⟩,
   ⟨59,9,true,(488751/1000000)⟩,
   ⟨34,8,false,(87277/200000)⟩,
   ⟨57,4,true,(231817/1000000)⟩,
   ⟨52,5,true,(33059/125000)⟩,
   ⟨48,9,false,(166679/250000)⟩,
   ⟨51,9,true,(499987/1000000)⟩,
   ⟨47,5,false,(449177/1000000)⟩,
   ⟨53,2,true,(761823/1000000)⟩,
   ⟨53,7,false,(154231/250000)⟩,
   ⟨62,2,false,(83881/100000)⟩,
   ⟨64,4,false,(414433/1000000)⟩,
   ⟨64,5,false,(44739/100000)⟩,
   ⟨65,1,false,(405911/500000)⟩,
   ⟨65,10,true,(887323/1000000)⟩,
   ⟨8,8,false,(433037/1000000)⟩,
   ⟨19,8,true,(249451/1000000)⟩,
   ⟨49,11,true,(114557/1000000)⟩,
   ⟨32,3,false,(362977/500000)⟩,
   ⟨27,3,false,(362267/500000)⟩,
   ⟨42,12,true,(16019/100000)⟩,
   ⟨45,0,false,(835207/1000000)⟩,
   ⟨45,3,true,(134053/200000)⟩,
   ⟨45,12,false,(214459/1000000)⟩,
   ⟨45,13,true,(986343/1000000)⟩,
   ⟨39,11,false,(300111/1000000)⟩,
   ⟨56,0,true,(410627/500000)⟩,
   ⟨56,6,true,(830931/1000000)⟩,
   ⟨33,1,true,(376463/500000)⟩,
   ⟨33,6,false,(842133/1000000)⟩,
   ⟨33,7,true,(285787/500000)⟩,
   ⟨41,8,true,(254921/1000000)⟩,
   ⟨59,9,true,(101061/200000)⟩,
   ⟨34,8,false,(104243/250000)⟩,
   ⟨57,4,true,(240611/1000000)⟩,
   ⟨52,5,true,(138151/500000)⟩,
   ⟨48,9,false,(658697/1000000)⟩,
   ⟨51,9,true,(257659/500000)⟩,
   ⟨47,5,false,(441539/1000000)⟩,
   ⟨53,2,true,(157831/200000)⟩,
   ⟨53,7,false,(61339/100000)⟩,
   ⟨62,2,false,(835207/1000000)⟩,
   ⟨63,8,false,(81771/200000)⟩,
   ⟨63,9,true,(53013/100000)⟩,
   ⟨67,8,false,(101459/250000)⟩,
   ⟨64,4,false,(383121/1000000)⟩,
   ⟨64,5,false,(105117/250000)⟩,
   ⟨65,1,false,(803937/1000000)⟩,
   ⟨65,3,false,(90543/125000)⟩,
   ⟨65,10,true,(945921/1000000)⟩,
   ⟨65,11,false,(59473/200000)⟩,
   ⟨1,5,true,(69333/250000)⟩,
   ⟨18,8,true,(2053/8000)⟩,
   ⟨19,8,true,(257807/1000000)⟩]

theorem midRootpmmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmm) : midRootpmmppmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpmm) : boxRootpmmppmpmm.Holds x := by
  have hb := midRootpmmppmpmm_sound S hp
  have hf := factorsRootpmmppmpmm_sound S hp
  have b0 : Box.Holds [((404761/500000),(422997/500000)),((313699/500000),(422997/500000)),((18359/31250),(422997/500000)),((313699/500000),(29721/40000)),((45841/200000),(89487/200000)),((222939/1000000),(95661/200000)),((51271/62500),(171459/200000)),((370671/1000000),(640587/1000000)),((231247/1000000),(223333/500000)),((57121/125000),(68737/100000)),((787169/1000000),1),((53241/500000),(207969/500000)),((139153/1000000),(12739/50000)),((485179/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((404761/500000),(52771/62500)),((633833/1000000),(421449/500000)),((164697/250000),(52771/62500)),((633833/1000000),(29721/40000)),((9201/40000),(89487/200000)),((237201/1000000),(23221/50000)),((821947/1000000),(171459/200000)),((14743/31250),(632267/1000000)),((1481/6250),(223333/500000)),((465829/1000000),(135953/200000)),((402843/500000),1),((110333/1000000),(164181/500000)),((36397/250000),(12739/50000)),((121501/125000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmpmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((404761/500000),(421821/500000)),((634561/1000000),(168379/200000)),((675003/1000000),(843749/1000000)),((634797/1000000),(741339/1000000)),((57567/250000),(44481/100000)),((244537/1000000),(459417/1000000)),((822519/1000000),(213127/250000)),((241223/500000),(156701/250000)),((237171/1000000),(89083/200000)),((23861/50000),(675877/1000000)),((205567/250000),1),((22093/200000),(16101/50000)),((18319/125000),(126547/500000)),((486263/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmppmpmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((407787/500000),(842423/1000000)),((634797/1000000),(210401/250000)),((679687/1000000),(421821/500000)),((162671/250000),(740689/1000000)),((57577/250000),(110591/250000)),((248431/1000000),(45709/100000)),((411907/500000),(425467/500000)),((485369/1000000),(24999/40000)),((237227/1000000),(443761/1000000)),((96241/200000),(336957/500000)),((4153/5000),1),((110503/1000000),(39917/125000)),((75251/500000),(240507/1000000)),((488703/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmppmpmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((12751/15625),(420049/500000)),((162671/250000),(16521/20000)),((346231/500000),(842423/1000000)),((329781/500000),(736901/1000000)),((115159/500000),(440689/1000000)),((10227/40000),(455463/1000000)),((413047/500000),(212187/250000)),((53481/100000),(624453/1000000)),((240007/1000000),(221609/500000)),((241177/500000),(672409/1000000)),((836731/1000000),1),((112583/1000000),(78643/250000)),((31059/200000),(116317/500000)),((245161/250000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpmmppmpmm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((408837/500000),(83881/100000)),((141031/200000),(816323/1000000)),((739689/1000000),(420049/500000)),((1327/2000),(11482/15625)),((57709/250000),(17391/40000)),((16079/62500),(452861/1000000)),((413681/500000),(845049/1000000)),((275389/500000),(124401/200000)),((241823/1000000),(87277/200000)),((488751/1000000),(334773/500000)),((847377/1000000),1),((4557/40000),(305327/1000000)),((15789/100000),(114619/500000)),((982141/1000000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootpmmppmpmm.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((410627/500000),(835207/1000000)),((376463/500000),(405911/500000)),((761823/1000000),(83881/100000)),((134053/200000),(362267/500000)),((240611/1000000),(414433/1000000)),((33059/125000),(44739/100000)),((830931/1000000),(842133/1000000)),((285787/500000),(154231/250000)),((254921/1000000),(104243/250000)),((101061/200000),(166679/250000)),((887323/1000000),1),((114557/1000000),(300111/1000000)),((16019/100000),(214459/1000000)),((986343/1000000),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootpmmppmpmm.drop 192).take 32) (by decide +kernel)
  have b7 : Box.Holds [((410627/500000),(835207/1000000)),((376463/500000),(803937/1000000)),((157831/200000),(835207/1000000)),((134053/200000),(90543/125000)),((240611/1000000),(383121/1000000)),((69333/250000),(105117/250000)),((830931/1000000),(842133/1000000)),((285787/500000),(61339/100000)),((257807/1000000),(101459/250000)),((53013/100000),(658697/1000000)),((945921/1000000),1),((114557/1000000),(59473/200000)),((16019/100000),(214459/1000000)),((986343/1000000),1)] x :=
    refineBox_sound b6 hf (cs := (cutsRootpmmppmpmm.drop 224).take 19) (by decide +kernel)
  exact b7

def combinationRootpmmppmpmm : Combination := ⟨[.coordinate 1 true,.coordinate 10 false,.coordinate 13 false,.coordinate 10 true,.coordinate 0 true,.coordinate 1 false,.coordinate 2 true,.coordinate 3 true,.coordinate 6 false,.coordinate 8 true,.coordinate 7 false,.coordinate 9 true,.coordinate 11 true,.coordinate 3 false,.coordinate 12 true,.coordinate 0 false,.coordinate 13 true,.coordinate 6 true,.coordinate 9 false,.coordinate 2 false,.coordinate 4 false,.coordinate 5 false,.coordinate 11 false,.coordinate 4 true,.physical 62,.coordinate 7 true,.coordinate 5 true,.coordinate 12 false,.coordinate 8 false,.physical 42,.physical 36,.physical 45,.physical 56,.physical 33,.physical 46,.physical 41,.physical 34,.physical 57,.physical 52,.physical 53,.physical 38,.physical 66,.physical 64,.physical 65,.physical 68,.physical 31,.physical 2,.physical 10,.physical 12,.physical 13,.physical 14,.physical 15,.physical 16,.physical 17,.physical 22,.physical 24,.physical 25,.physical 26],
   [(6,[0,1]),
    (24,[0,2]),
    (1,[1,3]),
    (5,[0,4,5]),
    (4,[4,5,6]),
    (439,[4,7,8]),
    (2,[4,9,10]),
    (4,[4,5,11]),
    (8,[1,3,4]),
    (15,[4,5,12]),
    (16,[4,12,13]),
    (14,[4,14,15]),
    (2,[4,10,14]),
    (35,[1,4,16]),
    (5,[0,0,2]),
    (80,[0,1,6]),
    (164,[0,2,6]),
    (12,[0,15,17]),
    (6,[0,2,9]),
    (26,[0,2,3]),
    (3,[0,5,12]),
    (3,[0,1,12]),
    (13,[0,14,15]),
    (40,[0,2,16]),
    (34,[0,1,15]),
    (78,[0,2,15]),
    (10,[0,5,10]),
    (1,[0,5,18]),
    (10,[0,13,19]),
    (1,[0,19,20]),
    (2,[0,2,21]),
    (38,[0,2,22]),
    (9,[1,6,6]),
    (4,[6,18,23]),
    (29,[6,15,17]),
    (12,[2,6,9]),
    (1,[5,6,11]),
    (5,[1,3,6]),
    (4,[6,14,19]),
    (17,[5,6,8]),
    (73,[1,6,13]),
    (193,[2,6,13]),
    (9,[6,13,24]),
    (5,[1,6,20]),
    (10,[2,6,20]),
    (4,[6,8,24]),
    (106,[2,3,7]),
    (17,[5,7,16]),
    (219,[2,7,16]),
    (7,[1,23,25]),
    (14,[2,23,25]),
    (1,[9,10,26]),
    (2,[3,15,17]),
    (29,[12,17,24]),
    (15,[15,16,17]),
    (427,[13,15,17]),
    (4,[2,13,17]),
    (3,[2,17,18]),
    (46,[1,17,24]),
    (17,[2,17,24]),
    (2,[20,25,25]),
    (19,[2,3,25]),
    (16,[1,16,25]),
    (5,[19,20,25]),
    (10,[2,9,16]),
    (3,[10,11,14]),
    (2,[5,11,21]),
    (48,[3,5,10]),
    (1,[3,20,24]),
    (1,[1,3,21]),
    (9,[1,2,3]),
    (68,[5,10,16]),
    (3,[16,20,24]),
    (2,[1,16,24]),
    (38,[13,15,15]),
    (382,[13,15,19]),
    (3,[15,19,20]),
    (121,[15,19,27]),
    (2,[15,20,28]),
    (2,[10,15,28]),
    (85,[1,15,27]),
    (89,[2,15,27]),
    (3,[5,19,21]),
    (1,[5,10,20]),
    (2,[5,21,28]),
    (12,[5,8,10]),
    (29,[5,10,22]),
    (17,[5,10,27]),
    (38,[1,19,27]),
    (179,[2,19,27]),
    (8,[8,13,24]),
    (77,[2,13,22]),
    (2,[18,20,24]),
    (1,[1,20,22]),
    (17,[8,24,27]),
    (9,[1,22,27]),
    (5,[0,29]),
    (26,[3,29]),
    (40,[16,29]),
    (15,[22,29]),
    (4,[30]),
    (17,[0,30]),
    (4,[6,30]),
    (47,[3,30]),
    (179,[16,30]),
    (21,[31]),
    (2,[4,31]),
    (108,[6,31]),
    (59,[3,31]),
    (40,[16,31]),
    (4,[8,31]),
    (16,[22,31]),
    (11,[0,32]),
    (33,[6,32]),
    (48,[3,32]),
    (32,[16,32]),
    (93,[22,32]),
    (55,[27,32]),
    (11,[33]),
    (10,[0,33]),
    (4,[6,33]),
    (4,[25,33]),
    (1,[11,33]),
    (123,[3,33]),
    (412,[16,33]),
    (1,[20,33]),
    (29,[22,33]),
    (17,[27,33]),
    (6,[34]),
    (12,[4,34]),
    (8,[0,34]),
    (16,[6,34]),
    (10,[16,34]),
    (3,[10,34]),
    (1,[20,35]),
    (4,[15,36]),
    (4,[37]),
    (9,[6,37]),
    (5,[3,37]),
    (6,[16,37]),
    (1,[10,37]),
    (1,[17,38]),
    (3,[25,38]),
    (2,[9,38]),
    (2,[11,38]),
    (14,[5,39]),
    (7,[40]),
    (2,[25,40]),
    (1,[11,40]),
    (16,[3,40]),
    (32,[16,40]),
    (2,[1,41]),
    (5,[25,42]),
    (2,[11,42]),
    (3,[19,42]),
    (2,[28,42]),
    (6,[43]),
    (3,[0,43]),
    (9,[6,43]),
    (26,[3,43]),
    (32,[16,43]),
    (8,[8,43]),
    (4,[1,44]),
    (10,[0,45]),
    (4,[6,45]),
    (3,[1,46]),
    (4,[2,47]),
    (4,[1,48]),
    (7,[2,48]),
    (19,[1,49]),
    (36,[2,49]),
    (1,[2,50]),
    (8,[17,51]),
    (85,[1,52]),
    (395,[2,52]),
    (1,[5,53]),
    (10,[2,54]),
    (1000,[2,55]),
    (3,[1,56]),
    (91,[1,57])]⟩

theorem terminalRootpmmppmpmm_checked : combinationRootpmmppmpmm.check polynomialsRootpmmppmpmm boxRootpmmppmpmm = true := by decide +kernel

theorem caseRootpmmppmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmpmm) : False :=
  Combination.false_of_check (boxRootpmmppmpmm_sound S hp) (factorsRootpmmppmpmm_sound S hp) terminalRootpmmppmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
