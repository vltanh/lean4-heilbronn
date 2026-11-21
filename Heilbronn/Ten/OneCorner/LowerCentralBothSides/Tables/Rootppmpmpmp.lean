module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpm

/-! Exact signed and affine deductions for rootppmpmpmp. -/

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

def pathRootppmpmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) true,Bracket.fact (4,5,7) false,Bracket.fact (2,6,7) true]

def inputRootppmpmpmp : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(292323/500000)),((318439/1000000),(171459/200000)),((230007/1000000),(84319/125000)),((215691/1000000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

theorem inputRootppmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmp) : inputRootppmpmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmp) (by decide +kernel) hp))) (boxRootppmpmpm_sound S (scope_sound (earlier := pathRootppmpmpm) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmpmp : List SignStep := [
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
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,0,8) true)]

def tableRootppmpmpmp : List SFact := conclusions (initial ++ pathRootppmpmpmp) traceRootppmpmpmp

theorem signsRootppmpmpmp_checked :
    replaySigns inputRootppmpmpmp (initial ++ pathRootppmpmpmp) traceRootppmpmpmp = some tableRootppmpmpmp := by decide +kernel

theorem signsRootppmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmp) : AllHold (SFact.Holds V) tableRootppmpmpmp :=
  S.stage_signs hp (inputRootppmpmpmp_sound S hp) signsRootppmpmpmp_checked

def seedsRootppmpmpmp : List (Seed × ℚ) := [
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
   (.ancestor ⟨38,true,(156869/1000000)⟩ 4,(156869/1000000)),
   (.floor (0,3,9) true,(123738263209/250000000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.floor (1,2,3) true,(8361403/20000000)),
   (.floor (1,2,4) true,(411107640271/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 5,(37697/250000)),
   (.cost (1,4,5) false [7],(279/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 6,(121583/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,7) true [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 7,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,9) false [6],(279/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,6,8) false [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(30031073733/40000000000)),
   (.cap (0,1,3) false .box,(876129/1000000)),
   (.cap (0,1,4) false .box,(30031073733/40000000000)),
   (.cap (0,1,8) false .box,(876129/1000000)),
   (.cap (0,3,4) true .box,(211863769/250000000)),
   (.cap (0,4,8) false .box,(955496658691/1000000000000)),
   (.cap (0,8,9) true .box,(494240146529/500000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 8,(721/1000)),
   (.cap (1,2,4) true .box,(34277/40000)),
   (.cap (1,3,4) true .box,(11638597/20000000)),
   (.cap (2,3,4) true .box,(293952171661/500000000000)),
   (.cap (2,4,9) true .box,(750779/1000000)),
   (.cap (3,4,5) true .box,(345847723639/500000000000)),
   (.cap (3,5,9) false .box,(189712913741/250000000000)),
   (.cap (4,5,8) true .box,(790765017917/1000000000000)),
   (.cap (5,8,9) true .box,(24178125943/31250000000))]

def ancestorsRootppmpmpmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppmpmpm 55,
   recordAt recordsRootppmpmpm 56,
   recordAt recordsGlobalFinal 124,
   recordAt recordsGlobalFinal 126,
   recordAt recordsGlobalFinal 134,
   recordAt recordsGlobalFinal 132,
   recordAt recordsRootppmpmpm 29]

theorem seedsRootppmpmpmp_checked :
    (seedsRootppmpmpmp.all (fun (b,v) => b.check inputRootppmpmpmp tableRootppmpmpmp ancestorsRootppmpmpmp v)) = true := by decide +kernel

theorem ancestorsRootppmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmp) : RecordsHold A ancestorsRootppmpmpmp := by
  intro i hi
  have h : i < 9 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppmpmpm_sound S (scope_sound (earlier := pathRootppmpmpm) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 55
  · exact S.area_record (recordsRootppmpmpm_sound S (scope_sound (earlier := pathRootppmpmpm) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 56
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 134
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsRootppmpmpm_sound S (scope_sound (earlier := pathRootppmpmpm) (later := pathRootppmpmpmp) (by decide +kernel) hp)) 29

def stepsRootppmpmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [59,14,3],⟨135,false,(671581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [59,24,15],⟨16,false,(671581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [15,3,1,18,75],⟨35,true,(111551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [20,29,21,25,67],⟨127,true,(132513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [48,1,24,76,74],⟨36,true,(1743/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [44,5,36,11,64],⟨128,true,(75501/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 2 6 9)) [10,30,42,2,12,28,66],⟨69,true,(8169/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,50,7,34,1,41,65],⟨67,true,(2302/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,55,8,35,2,43,66],⟨79,true,(107819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [76,59,3],⟨135,false,(335789/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [24,78,59],⟨16,false,(671577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [50,78,81],⟨37,true,(8797/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [58,22,9,3,81,34,41],⟨567,true,(99729/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [58,22,9,3,82,35,43],⟨579,true,(18967/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,8,false⟩) [59,24,78,4,5,16],⟨68,true,(112911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,4,false⟩) [59,24,78,4,60,67],⟨146,false,(601417/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,8,false⟩) [59,24,78,4,11,79,38],⟨268,true,(20077/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,3,false⟩) [84,31,18,3,1,78],⟨35,true,(1743/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [84,31,18,3,60,89],⟨145,false,(313063/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [84,31,18,3,11,79,90],⟨258,true,(51027/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),6,3,4,false⟩) [64,57,80,88,13,46,47],⟨346,true,(117179/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [66,39,29,77,61,11,63],⟨78,false,(833093/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [67,45,29,25,59,62],⟨37,false,(73153/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [67,45,29,25,65,68],⟨237,false,(116901/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,3,5,false⟩) [67,45,29,25,83,70],⟨357,false,(577939/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [97,50,41,37,12,17,82],⟨69,true,(3311/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [97,50,41,37,22,23,32],⟨156,true,(61297/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [97,50,41,37,40,49,87],⟨569,true,(64347/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [69,55,43,39,22,27,33],⟨157,true,(2901/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,2,false⟩) [70,53,48,94,7,8,9],⟨26,true,(145469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [71,101,52,48,67,92,30],⟨146,false,(1061/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [71,101,52,48,38,93,44],⟨268,true,(14613/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [59,91,3],⟨135,false,(671577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [48,24,100],⟨135,true,(154297/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [54,29,102],⟨145,true,(7551/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [105,42,57],⟨289,true,(37863/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [94,48,53],⟨345,true,(303179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [48,52,101],⟨359,true,(157347/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [55,54,87],⟨459,true,(56167/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [109,5,36,11,64],⟨128,true,(162959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [41,1,34,7,77,78,96],⟨126,true,(64247/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,1,8,false⟩) [59,107,91,3,61,26],⟨158,false,(163893/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [84,100,18,3,60,104],⟨145,false,(308153/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [84,100,18,3,11,113,105],⟨258,true,(52999/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [97,50,41,37,22,107,102],⟨156,true,(16371/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [97,50,41,37,40,111,87],⟨569,true,(134373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [69,55,43,39,22,108,33],⟨157,true,(59447/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [71,119,52,48,67,116,30],⟨146,false,(523291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [71,119,52,48,38,117,109],⟨268,true,(120317/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),6,3,4,false⟩) [73,57,119,56,110,46,47],⟨346,true,(118263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [48,24,118],⟨135,true,(39621/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [54,29,120],⟨145,true,(152447/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [122,42,57],⟨289,true,(306317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [123,48,53],⟨345,true,(304263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [48,52,119],⟨359,true,(320373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [126,5,36,11,64],⟨128,true,(164667/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [84,118,18,3,60,121],⟨145,false,(153827/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [84,118,18,3,11,129,122],⟨258,true,(106707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [97,50,41,37,22,124,120],⟨156,true,(26551/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [97,50,41,37,40,128,87],⟨569,true,(135277/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [69,55,43,39,22,125,33],⟨157,true,(119247/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [71,133,52,48,67,130,30],⟨146,false,(522553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [71,133,52,48,38,131,126],⟨268,true,(60411/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),6,3,4,false⟩) [73,57,133,56,127,46,47],⟨346,true,(59197/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [48,24,132],⟨135,true,(63751/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [54,29,134],⟨145,true,(305247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [136,42,57],⟨289,true,(153411/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [137,48,53],⟨345,true,(152197/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [48,52,133],⟨359,true,(321277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [140,5,36,11,64],⟨128,true,(164919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [84,132,18,3,60,135],⟨145,false,(123041/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [84,132,18,3,11,143,136],⟨258,true,(26703/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [97,50,41,37,22,138,134],⟨156,true,(26619/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [97,50,41,37,40,142,87],⟨569,true,(135421/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [69,55,43,39,22,139,33],⟨157,true,(119291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [71,147,52,48,67,144,30],⟨146,false,(261237/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [71,147,52,48,38,145,140],⟨268,true,(120897/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),6,3,4,false⟩) [73,57,147,56,141,46,47],⟨346,true,(118409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [48,24,146],⟨135,true,(63819/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [54,29,148],⟨145,true,(305291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [150,42,57],⟨289,true,(306897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [151,48,53],⟨345,true,(304409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [48,52,147],⟨359,true,(321421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [154,5,36,11,64],⟨128,true,(164957/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [84,146,18,3,60,149],⟨145,false,(307597/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [84,146,18,3,11,157,150],⟨258,true,(106827/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,5,8,true⟩) [158,54,148,29,115,72],⟨578,false,(650787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [97,50,41,37,22,152,148],⟨156,true,(33289/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [97,50,41,37,40,156,87],⟨569,true,(33861/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [69,55,43,39,22,153,33],⟨157,true,(1864/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [71,162,52,48,67,158,30],⟨146,false,(261233/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [71,162,52,48,38,159,154],⟨268,true,(30227/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),6,3,4,false⟩) [73,57,162,56,155,46,47],⟨346,true,(118411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [84,161,18],⟨15,false,(445421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [48,24,161],⟨135,true,(79789/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [54,29,163],⟨145,true,(19081/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [165,42,57],⟨289,true,(76727/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [166,48,53],⟨345,true,(304411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [48,52,162],⟨359,true,(80361/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [170,5,36,11,64],⟨128,true,(82481/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [21,91,169,7,22,13,59],⟨245,true,(5779/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [84,161,18,3,60,164],⟨145,false,(615193/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [84,161,18,3,7,20,37],⟨235,true,(150859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [84,161,18,3,11,173,165],⟨258,true,(10683/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [84,161,18,3,16,26,51],⟨358,true,(56833/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [67,45,29,25,22,176,174],⟨257,true,(110473/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [175,54,163,29,60,167],⟨17,false,(7389/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [175,54,163,29,26,46,178],⟨378,true,(5243/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [97,50,41,37,22,168,163],⟨156,true,(133167/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [97,50,41,37,40,172,87],⟨569,true,(135447/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [69,55,43,39,22,169,33],⟨157,true,(119297/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [71,183,52,48,38,177,170],⟨268,true,(12091/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [48,24,182],⟨135,true,(319167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [54,29,184],⟨145,true,(305297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [185,42,57],⟨289,true,(30691/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [48,52,183],⟨359,true,(321447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [25,6,35,1,180],⟨139,true,(123817/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [84,182,18,3,7,20,37],⟨235,true,(7543/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [84,182,18,3,16,26,51],⟨358,true,(113667/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,8,false⟩) [106,48,182,24,5,16,19],⟨68,true,(161259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [97,50,41,37,22,186,184],⟨156,true,(133169/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [97,50,41,37,40,189,87],⟨569,true,(16931/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [194,3,18],⟨16,true,(319169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [84,194,18],⟨15,false,(13919/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [193,99,57],⟨89,true,(466163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [48,24,194],⟨135,true,(319169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [56,195,57],⟨589,true,(40181/125000)⟩⟩]

def recordsRootppmpmpmp : Array Endpoint := recordsThrough seedsRootppmpmpmp stepsRootppmpmpmp 127

theorem recordsRootppmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmp) : RecordsHold A recordsRootppmpmpmp := by
  have hsigns := signsRootppmpmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmpmp_sound S hp) (ancestorsRootppmpmpmp_sound S hp) seedsRootppmpmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmpmp stepsRootppmpmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmpmp stepsRootppmpmpmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpmpmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpmpmp stepsRootppmpmpmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpmpmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmpmpmp stepsRootppmpmpmp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppmpmpmp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppmpmpmp stepsRootppmpmpmp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppmpmpmp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootppmpmpmp stepsRootppmpmpmp 127) :=
    S.run_area hsigns h4 (ss := (stepsRootppmpmpmp.drop 120).take 7) (by decide +kernel)
  exact h5

def factorsRootppmpmpmp : List PhysicalFactor := [
   ⟨.endpoint (1,3,5) false 199,[((-319169/1000000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) true 78,[((-1743/15625),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,6) false 196,[((-319169/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (5,7,9) true 87,[((-18967/200000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootppmpmpmp : List Polynomial := factorsRootppmpmpmp.map PhysicalFactor.polynomial

theorem factorsRootppmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmp) : ∀ p ∈ polynomialsRootppmpmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpmpmp_sound S hp) (signsRootppmpmpmp_sound S hp) (recordsRootppmpmpmp_sound S hp)
  decide +kernel

def midRootppmpmpmp : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(292323/500000)),((318439/1000000),(171459/200000)),((230007/1000000),(84319/125000)),((215691/1000000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

def boxRootppmpmpmp : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(544477/1000000)),((182147/500000),(171459/200000)),((247069/1000000),(84319/125000)),((54463/250000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

def cutsRootppmpmpmp : List Cut := [
   ⟨2,6,true,(182147/500000)⟩,
   ⟨0,5,false,(544477/1000000)⟩,
   ⟨3,8,true,(54463/250000)⟩,
   ⟨1,7,true,(247069/1000000)⟩]

theorem midRootppmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmp) : midRootppmpmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmp) : boxRootppmpmpmp.Holds x := by
  have hb := midRootppmpmpmp_sound S hp
  have hf := factorsRootppmpmpmp_sound S hp
  have b0 : Box.Holds [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(544477/1000000)),((182147/500000),(171459/200000)),((247069/1000000),(84319/125000)),((54463/250000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpmpmp.drop 0).take 4) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
