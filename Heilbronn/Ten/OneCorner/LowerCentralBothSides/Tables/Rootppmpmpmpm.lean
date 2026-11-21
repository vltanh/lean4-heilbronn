module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmpmp

/-! Exact signed and affine deductions for rootppmpmpmpm. -/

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

def pathRootppmpmpmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) true,Bracket.fact (4,5,7) false,Bracket.fact (2,6,7) true,Bracket.fact (7,8,9) false]

def inputRootppmpmpmpm : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(544477/1000000)),((182147/500000),(171459/200000)),((247069/1000000),(84319/125000)),((54463/250000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

theorem inputRootppmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpm) : inputRootppmpmpmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpm) (by decide +kernel) hp))) (boxRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmpmpm : List SignStep := [
   .box (0,3,7) true (-11915093483/500000000000),
   .box (0,6,9) true (106883231/100000000000),
   .box (0,7,8) false (1506385513/62500000000),
   .box (1,3,5) false (22330999/500000000),
   .box (1,4,5) false (-93795124041/1000000000000),
   .box (2,3,5) true (26092615207/500000000000),
   .box (3,5,9) false (-31770213213/1000000000000),
   .box (4,5,8) true (34288347079/1000000000000),
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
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
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,6,7) false),
   .plucker ⟨9,0,6,7,8⟩ (Bracket.fact (9,6,7) true)]

def tableRootppmpmpmpm : List SFact := conclusions (initial ++ pathRootppmpmpmpm) traceRootppmpmpmpm

theorem signsRootppmpmpmpm_checked :
    replaySigns inputRootppmpmpmpm (initial ++ pathRootppmpmpmpm) traceRootppmpmpmpm = some tableRootppmpmpmpm := by decide +kernel

theorem signsRootppmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpm) : AllHold (SFact.Holds V) tableRootppmpmpmpm :=
  S.stage_signs hp (inputRootppmpmpmpm_sound S hp) signsRootppmpmpmpm_checked

def seedsRootppmpmpmpm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(36302099/125000000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.floor (0,1,4) false,(142293249/500000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,8) false,(123616321/250000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(145469/1000000)⟩ 1,(145469/1000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.floor (0,3,4) true,(7000070703/20000000000)),
   (.ancestor ⟨35,true,(1743/15625)⟩ 3,(1743/15625)),
   (.ancestor ⟨36,true,(1743/15625)⟩ 4,(1743/15625)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 5,(156869/1000000)),
   (.floor (0,3,9) true,(123738263209/250000000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.ancestor ⟨67,true,(2302/15625)⟩ 6,(2302/15625)),
   (.ancestor ⟨68,true,(161259/1000000)⟩ 7,(161259/1000000)),
   (.ancestor ⟨69,true,(3311/15625)⟩ 8,(3311/15625)),
   (.ancestor ⟨89,true,(466163/1000000)⟩ 9,(466163/1000000)),
   (.floor (1,2,3) true,(8361403/20000000)),
   (.floor (1,2,4) true,(411107640271/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(64247/500000)⟩ 10,(64247/500000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.ancestor ⟨135,true,(319169/1000000)⟩ 11,(319169/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 12,(37697/250000)),
   (.ancestor ⟨139,true,(123817/1000000)⟩ 13,(123817/1000000)),
   (.ancestor ⟨145,true,(305297/1000000)⟩ 14,(305297/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(133169/1000000)⟩ 15,(133169/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(7543/50000)⟩ 16,(7543/50000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 17,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨268,true,(12091/100000)⟩ 18,(12091/100000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(30691/100000)⟩ 19,(30691/100000)),
   (.ancestor ⟨345,true,(304411/1000000)⟩ 20,(304411/1000000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨358,true,(113667/1000000)⟩ 21,(113667/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(5243/50000)⟩ 22,(5243/50000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [7],(279/1000)),
   (.ancestor ⟨567,true,(99729/1000000)⟩ 23,(99729/1000000)),
   (.cost (5,6,8) false [],(93/1000)),
   (.ancestor ⟨569,true,(16931/125000)⟩ 24,(16931/125000)),
   (.ancestor ⟨589,true,(40181/125000)⟩ 25,(40181/125000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(30031073733/40000000000)),
   (.cap (0,1,3) false .box,(876129/1000000)),
   (.cap (0,1,4) false .box,(30031073733/40000000000)),
   (.ancestor ⟨15,false,(13919/31250)⟩ 26,(13919/31250)),
   (.ancestor ⟨16,false,(671577/1000000)⟩ 27,(671577/1000000)),
   (.cap (0,2,7) true .box,(2956768297/4000000000)),
   (.ancestor ⟨37,false,(73153/100000)⟩ 28,(73153/100000)),
   (.cap (0,3,9) true .box,(120064211/125000000)),
   (.cap (0,4,8) false .box,(955496658691/1000000000000)),
   (.cap (0,4,9) true .box,(750779/1000000)),
   (.ancestor ⟨78,false,(833093/1000000)⟩ 29,(833093/1000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 30,(721/1000)),
   (.cap (1,2,9) true .box,(289154839/500000000)),
   (.cap (1,3,4) true .box,(11638597/20000000)),
   (.ancestor ⟨135,false,(671577/1000000)⟩ 31,(671577/1000000)),
   (.ancestor ⟨145,false,(615193/1000000)⟩ 32,(615193/1000000)),
   (.cap (1,4,8) false .box,(32308258021/40000000000)),
   (.ancestor ⟨158,false,(163893/250000)⟩ 33,(163893/250000)),
   (.ancestor ⟨237,false,(116901/200000)⟩ 34,(116901/200000)),
   (.cap (2,4,9) true .box,(750779/1000000)),
   (.cap (2,7,8) false .box,(15543101403/25000000000)),
   (.cap (3,4,5) true .box,(345847723639/500000000000)),
   (.cap (3,4,9) true .box,(19772781867/40000000000)),
   (.ancestor ⟨357,false,(577939/1000000)⟩ 35,(577939/1000000)),
   (.cap (3,5,9) false .box,(189712913741/250000000000)),
   (.cap (4,5,8) true .box,(790765017917/1000000000000)),
   (.cap (4,5,9) false .box,(318692922257/500000000000)),
   (.cap (4,8,9) false .box,(346064771071/500000000000)),
   (.ancestor ⟨578,false,(650787/1000000)⟩ 36,(650787/1000000))]

def ancestorsRootppmpmpmpm : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsRootppmpmpmp 103,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppmpmpmp 91,
   recordAt recordsRootppmpmpmp 78,
   recordAt recordsGlobalFinal 124,
   recordAt recordsRootppmpmpmp 81,
   recordAt recordsRootppmpmpmp 193,
   recordAt recordsRootppmpmpmp 99,
   recordAt recordsRootppmpmpmp 198,
   recordAt recordsRootppmpmpmp 114,
   recordAt recordsRootppmpmpmp 199,
   recordAt recordsGlobalFinal 126,
   recordAt recordsRootppmpmpmp 190,
   recordAt recordsRootppmpmpmp 187,
   recordAt recordsRootppmpmpmp 194,
   recordAt recordsRootppmpmpmp 191,
   recordAt recordsGlobalFinal 132,
   recordAt recordsRootppmpmpmp 185,
   recordAt recordsRootppmpmpmp 188,
   recordAt recordsRootppmpmpmp 171,
   recordAt recordsRootppmpmpmp 192,
   recordAt recordsRootppmpmpmp 181,
   recordAt recordsRootppmpmpmp 86,
   recordAt recordsRootppmpmpmp 195,
   recordAt recordsRootppmpmpmp 200,
   recordAt recordsRootppmpmpmp 197,
   recordAt recordsRootppmpmpmp 84,
   recordAt recordsRootppmpmpmp 96,
   recordAt recordsRootppmpmpmp 95,
   recordAt recordsRootppmpmpmp 65,
   recordAt recordsRootppmpmpmp 106,
   recordAt recordsRootppmpmpmp 175,
   recordAt recordsRootppmpmpmp 115,
   recordAt recordsRootppmpmpmp 97,
   recordAt recordsRootppmpmpmp 98,
   recordAt recordsRootppmpmpmp 160]

theorem seedsRootppmpmpmpm_checked :
    (seedsRootppmpmpmpm.all (fun (b,v) => b.check inputRootppmpmpmpm tableRootppmpmpmpm ancestorsRootppmpmpmpm v)) = true := by decide +kernel

theorem ancestorsRootppmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpm) : RecordsHold A ancestorsRootppmpmpmpm := by
  intro i hi
  have h : i < 37 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 103
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 91
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 78
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 81
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 193
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 99
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 198
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 114
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 199
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 190
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 187
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 194
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 191
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 185
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 188
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 171
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 192
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 181
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 86
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 195
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 200
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 197
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 84
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 96
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 95
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 65
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 106
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 175
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 115
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 97
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 98
  · exact S.area_record (recordsRootppmpmpmp_sound S (scope_sound (earlier := pathRootppmpmpmp) (later := pathRootppmpmpmpm) (by decide +kernel) hp)) 160

def stepsRootppmpmpmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [19,20,67],⟨78,true,(401587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [44,45,67],⟨278,true,(30691/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [63,64,67],⟨578,true,(285729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [101,4,38,10,81],⟨128,true,(192541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 6 7 9)) [44,16,68,6,46,14,77],⟨269,true,(97163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [100,35,70,2,22,34,87],⟨79,true,(3317/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [101,35,70,24,47,34,87],⟨279,true,(118011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [102,35,70,33,66,34,87],⟨579,true,(105063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [1,68,32,19,5,53,78],⟨167,true,(95191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [12,69,50,21,15,59,79],⟨369,true,(6281/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 3 9)) [1,70,32,100,5,55,78],⟨178,true,(25823/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [90,106,61],⟨247,false,(67471/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [51,109,65],⟨359,true,(20559/62500)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [101,111],⟨248,true,(72487/500000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [59,93],⟨369,true,(28837/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [71,25,8,3,19,108,44],⟨567,true,(100001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [75,36,17,3,10,103,45],⟨258,true,(110649/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,2,8,false⟩) [77,53,19,14,10,42,101],⟨268,true,(125619/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,0,9,false⟩) [78,114,21,14,78],⟨69,false,(704777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [89,53,44,41,11,16,105],⟨69,true,(114427/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,112,107],⟨569,true,(71807/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,2,3,true⟩) [91,67,117,44,89,42],⟨236,false,(395729/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [94,115,53,51,42,116,101],⟨268,true,(130261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [95,120,114,51,84,86,35],⟨146,false,(522107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,4,9,true⟩) [95,120,114,51,93,97],⟨469,false,(532197/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [124,68,61,58,24,26,27],⟨127,true,(15479/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [124,68,61,58,33,36,37],⟨157,true,(137117/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [98,70,61,60,2,4,5],⟨17,true,(172687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [98,70,61,60,113,90],⟨247,false,(264769/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,7),6,3,4,false⟩) [99,67,64,115,48,49,50],⟨346,true,(123211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [20,119,69],⟨89,true,(483113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,126],⟨145,true,(323117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [44,122,67],⟨278,true,(316261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [122,104,69],⟨289,true,(40053/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [129,51,56],⟨345,true,(309211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,120],⟨359,true,(380799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [115,64,67],⟨578,true,(286001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [64,120,69],⟨589,true,(164807/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [132,4,110,10,81],⟨128,true,(202123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [44,1,108,6,125,14,77],⟨126,true,(132363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [100,35,70,2,130,34,87],⟨79,true,(16829/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [132,35,70,24,133,34,87],⟨279,true,(120643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [136,35,70,131,137,34,87],⟨579,true,(54043/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [44,135,68,40,141,51,94],⟨269,true,(52483/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,53,6,108,1,44,82],⟨67,true,(4619/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [1,68,32,144,5,53,78],⟨167,true,(95253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [144,20,67],⟨78,true,(402067/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [132,128],⟨248,true,(76277/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [71,25,8,3,144,145,44],⟨567,true,(25017/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [75,36,17,3,73,123],⟨145,false,(76893/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [75,36,17,3,10,138,122],⟨258,true,(113271/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [149,57,126,34,73,74],⟨17,false,(118221/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [149,57,126,34,31,50,52],⟨378,true,(104861/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,5,8,true⟩) [149,57,126,34,88,96],⟨578,false,(26031/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [89,53,44,41,11,16,140],⟨69,true,(46037/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [89,53,44,41,25,28,126],⟨156,true,(34001/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,135,142],⟨569,true,(6157/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [94,148,53,51,42,150,132],⟨268,true,(33047/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [95,156,114,51,84,149,35],⟨146,false,(260811/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,4,9,true⟩) [95,156,114,51,93,97],⟨469,false,(530253/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [159,68,61,58,24,139,27],⟨127,true,(9731/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [159,68,61,58,131,155,37],⟨157,true,(70451/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [98,70,61,60,147,90],⟨247,false,(13213/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,7),6,3,4,false⟩) [153,67,64,148,134,49,50],⟨346,true,(123897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [75,155,17],⟨15,false,(442573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [20,154,69],⟨89,true,(121111/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [51,29,155],⟨135,true,(80501/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,161],⟨145,true,(163451/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [44,157,67],⟨278,true,(79547/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [157,143,69],⟨289,true,(165077/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [163,51,56],⟨345,true,(309897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,156],⟨359,true,(39111/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [148,64,67],⟨578,true,(71517/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [64,156,69],⟨589,true,(13597/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [30,5,39,1,151],⟨139,true,(6191/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [168,4,110,10,81],⟨128,true,(203267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [44,1,145,6,160,14,77],⟨126,true,(26503/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [146,35,70,2,165,34,87],⟨79,true,(134841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [168,35,70,24,169,34,87],⟨279,true,(24397/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [172,35,70,167,173,34,87],⟨579,true,(109717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [44,171,68,40,178,51,94],⟨269,true,(106841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 4 6 8 9)) [69,170,62,51,59,52,95],⟨468,true,(56981/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,53,6,145,1,44,82],⟨67,true,(147821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [1,68,174,182,5,53,78],⟨167,true,(19051/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 3 9)) [1,70,174,146,5,152,78],⟨178,true,(64589/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [60,34,184],⟨148,true,(157589/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [56,181,64],⟨458,true,(149981/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [168,162],⟨248,true,(769/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [71,25,8,3,182,183,44],⟨567,true,(10007/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [75,155,17,3,73,158],⟨145,false,(153769/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [75,155,17,3,6,23,41],⟨235,true,(75567/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [75,155,17,3,10,175,157],⟨258,true,(3553/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [75,155,17,3,15,31,54],⟨358,true,(7121/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,8,false⟩) [85,51,155,29,4,15,18],⟨68,true,(161529/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [189,57,161,34,73,164],⟨17,false,(590659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [189,57,161,34,31,50,192],⟨378,true,(104903/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [189,57,161,34,185,186],⟨478,true,(93009/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,5,8,true⟩) [189,57,161,34,88,96],⟨578,false,(16269/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [89,53,44,41,11,16,177],⟨69,true,(230327/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [89,53,44,41,25,166,161],⟨156,true,(68529/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,171,179],⟨569,true,(78339/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [94,188,53,51,42,191,168],⟨268,true,(66283/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [95,200,114,51,84,189,35],⟨146,false,(32591/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,4,9,true⟩) [95,200,114,51,93,97],⟨469,false,(264867/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [203,68,61,58,24,176,27],⟨127,true,(19473/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [203,68,61,58,167,199,37],⟨157,true,(70899/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [98,70,61,196,187,90],⟨247,false,(528353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,7),6,3,4,false⟩) [197,67,64,188,170,49,50],⟨346,true,(30999/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [75,199,17],⟨15,false,(441519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [182,193,67],⟨78,true,(8047/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [193,198,69],⟨89,true,(60607/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [51,29,199],⟨135,true,(161529/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,205],⟨145,true,(163899/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [196,34,184],⟨148,true,(315187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [44,201,67],⟨278,true,(159283/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [201,180,69],⟨289,true,(332407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [207,51,56],⟨345,true,(77499/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,200],⟨359,true,(393863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [196,61,70],⟨489,true,(279009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [188,64,67],⟨578,true,(28607/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [64,200,69],⟨589,true,(171339/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [30,5,39,1,194],⟨139,true,(61957/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [57,213,186,34,189],⟨478,true,(93011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [214,4,184,10,81],⟨128,true,(101749/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [44,1,183,6,204,14,77],⟨126,true,(132529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [209,35,70,2,210,34,87],⟨79,true,(134921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [214,35,70,24,215,34,87],⟨279,true,(7643/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [219,35,70,212,220,34,87],⟨579,true,(110137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [44,217,68,190,226,51,94],⟨269,true,(107377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 4 6 8 9)) [69,216,218,51,59,192,95],⟨468,true,(57037/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [31,17,15,199,4,51,72],⟨568,true,(11629/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,53,6,183,1,44,82],⟨67,true,(73911/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [1,68,221,231,5,53,78],⟨167,true,(9527/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 3 9)) [1,70,221,209,5,195,78],⟨178,true,(64629/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [222,34,233],⟨148,true,(315269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [56,229,230],⟨458,true,(150053/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [214,206],⟨248,true,(77017/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [71,25,8,3,231,232,44],⟨567,true,(12509/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [75,199,17,3,73,202],⟨145,false,(615053/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [75,199,17,3,6,23,41],⟨235,true,(30247/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [75,199,17,3,10,223,201],⟨258,true,(5689/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [75,199,17,3,15,31,54],⟨358,true,(114037/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,8,false⟩) [85,51,199,29,4,15,18],⟨68,true,(161629/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [238,57,205,34,73,208],⟨17,false,(590493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [238,57,205,34,31,50,241],⟨378,true,(52459/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [238,57,205,34,234,235],⟨478,true,(11631/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,5,8,true⟩) [238,57,205,34,88,96],⟨578,false,(130151/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [89,53,44,41,11,16,225],⟨69,true,(115191/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [89,53,44,41,25,211,205],⟨156,true,(17171/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,217,227],⟨569,true,(78701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [94,237,53,51,42,240,214],⟨268,true,(132641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [95,249,114,51,84,238,35],⟨146,false,(521409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,4,9,true⟩) [95,249,114,51,93,97],⟨469,false,(529597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [252,68,61,58,24,224,27],⟨127,true,(77901/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [252,68,61,58,212,248,37],⟨157,true,(142023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [98,70,61,245,236,90],⟨247,false,(528321/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,7),6,3,4,false⟩) [246,67,230,237,216,49,50],⟨346,true,(124011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [75,248,17],⟨15,false,(441209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [231,242,67],⟨78,true,(402451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [242,247,69],⟨89,true,(485011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [51,29,248],⟨135,true,(40421/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,254],⟨145,true,(328023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [245,34,233],⟨148,true,(157653/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [44,250,67],⟨278,true,(318641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [250,228,69],⟨289,true,(166509/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [256,51,56],⟨345,true,(310011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,249],⟨359,true,(394587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [245,61,70],⟨489,true,(34881/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [237,230,67],⟨578,true,(35763/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [230,249,69],⟨589,true,(171717/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [30,5,39,1,243],⟨139,true,(30987/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [57,262,235,34,238],⟨478,true,(46527/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [263,4,233,10,81],⟨128,true,(6361/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [44,1,232,6,253,14,77],⟨126,true,(26507/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [258,35,70,2,259,34,87],⟨79,true,(2699/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [263,35,70,24,264,34,87],⟨279,true,(122367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [268,35,70,261,269,34,87],⟨579,true,(55127/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [44,266,68,239,275,51,94],⟨269,true,(53761/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 4 6 8 9)) [69,265,267,51,59,241,95],⟨468,true,(57059/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [31,17,15,248,4,51,72],⟨568,true,(2909/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,53,6,232,1,44,82],⟨67,true,(5913/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [1,68,270,280,5,53,78],⟨167,true,(3811/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 3 9)) [1,70,270,258,5,244,78],⟨178,true,(129287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [271,34,282],⟨148,true,(315341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [56,278,279],⟨458,true,(150103/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [263,255],⟨248,true,(154081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [71,25,8,3,280,281,44],⟨567,true,(100073/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [75,248,17,3,73,251],⟨145,false,(615047/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [75,248,17,3,6,23,41],⟨235,true,(30253/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [75,248,17,3,10,272,250],⟨258,true,(56899/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [75,248,17,3,15,31,54],⟨358,true,(57033/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,8,false⟩) [85,51,248,29,4,15,18],⟨68,true,(161659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [287,57,254,34,73,257],⟨17,false,(118089/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [287,57,254,34,31,50,290],⟨378,true,(104923/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [287,57,254,34,283,284],⟨478,true,(3723/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,5,8,true⟩) [287,57,254,34,88,96],⟨578,false,(650753/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [89,53,44,41,11,16,274],⟨69,true,(115201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [89,53,44,41,25,260,254],⟨156,true,(137453/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,266,276],⟨569,true,(157597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [94,286,53,51,42,289,263],⟨268,true,(8291/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [95,298,114,51,84,287,35],⟨146,false,(130349/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,4,9,true⟩) [95,298,114,51,93,97],⟨469,false,(529561/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [301,68,61,58,24,273,27],⟨127,true,(4869/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [301,68,61,58,261,297,37],⟨157,true,(444/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [98,70,61,294,285,90],⟨247,false,(105663/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,7),6,3,4,false⟩) [295,67,279,286,265,49,50],⟨346,true,(124013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [75,297,17],⟨15,false,(110281/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [280,291,67],⟨78,true,(100621/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [291,296,69],⟨89,true,(485061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [51,29,297],⟨135,true,(323453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,303],⟨145,true,(4101/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [294,34,282],⟨148,true,(157681/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [44,299,67],⟨278,true,(4979/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [299,277,69],⟨289,true,(166589/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [305,51,56],⟨345,true,(310013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [51,53,286],⟨357,true,(286073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,298],⟨359,true,(197391/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [294,61,70],⟨489,true,(11163/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [286,279,67],⟨578,true,(286161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [279,298,69],⟨589,true,(68737/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [30,5,39,1,292],⟨139,true,(123959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [57,311,284,34,287],⟨478,true,(46539/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [312,4,282,10,81],⟨128,true,(50891/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [44,1,281,6,302,14,77],⟨126,true,(132537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [307,35,70,2,308,34,87],⟨79,true,(1687/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [312,35,70,24,313,34,87],⟨279,true,(122387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [318,35,70,310,319,34,87],⟨579,true,(13787/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [44,316,68,288,325,51,94],⟨269,true,(53781/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 4 6 8 9)) [69,314,317,51,59,290,95],⟨468,true,(28533/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [31,17,15,297,4,51,72],⟨568,true,(93103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,53,6,281,1,44,82],⟨67,true,(73913/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [1,68,320,330,5,53,78],⟨167,true,(95277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 3 9)) [1,70,320,307,5,293,78],⟨178,true,(8081/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [321,34,332],⟨148,true,(157687/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [56,328,329],⟨458,true,(60047/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,8))) [286,329,67],⟨578,true,(8943/31250)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [312,304],⟨248,true,(15409/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [75,297,17,3,73,300],⟨145,false,(123009/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [75,297,17,3,6,23,41],⟨235,true,(151273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [75,297,17,3,10,322,299],⟨258,true,(56901/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [75,297,17,3,15,31,54],⟨358,true,(57037/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,1,9,true⟩) [77,53,330,14,5,320,39],⟨169,true,(12407/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,0,7,false⟩) [78,114,296,14,77,324],⟨67,false,(260543/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,8,false⟩) [85,51,297,29,4,15,18],⟨68,true,(161667/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [337,57,303,34,73,306],⟨17,false,(590431/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [337,57,303,34,31,50,340],⟨378,true,(26231/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [337,57,303,34,333,334],⟨478,true,(18617/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [89,53,44,41,25,309,303],⟨156,true,(34369/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,316,326],⟨569,true,(157657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [94,286,53,51,42,339,312],⟨268,true,(132659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [95,348,114,51,84,337,35],⟨146,false,(32587/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,4,9,true⟩) [95,348,114,51,93,97],⟨469,false,(529549/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [351,68,61,58,310,347,37],⟨157,true,(28419/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [98,70,61,346,336,90],⟨247,false,(264157/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [75,347,17],⟨15,false,(441101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [330,343,67],⟨78,true,(402493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [51,29,347],⟨135,true,(80869/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,352],⟨145,true,(65619/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [346,34,332],⟨148,true,(315381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [44,349,67],⟨278,true,(318659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [349,327,69],⟨289,true,(333221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,348],⟨359,true,(197421/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [346,61,70],⟨489,true,(55817/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [329,348,69],⟨589,true,(4297/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [30,5,39,1,344],⟨139,true,(123961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [57,358,334,34,337],⟨478,true,(46543/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [359,4,332,10,81],⟨128,true,(203567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [24,13,357,6,25,12,72],⟨245,true,(148581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [359,35,70,24,360,34,87],⟨279,true,(122393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [335,35,70,357,363,34,87],⟨579,true,(27577/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [44,361,68,338,368,51,94],⟨269,true,(53787/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 4 6 8 9)) [69,314,362,51,59,340,95],⟨468,true,(14267/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [31,17,15,347,4,51,72],⟨568,true,(93107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,53,6,331,1,44,82],⟨67,true,(147827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 3 9)) [1,70,364,355,5,345,78],⟨178,true,(64649/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [365,34,374],⟨148,true,(39423/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [349,370,69],⟨289,true,(333233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [56,371,372],⟨458,true,(300243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,8))) [286,372,67],⟨578,true,(14309/50000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [359,353],⟨248,true,(38523/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [75,347,17,3,6,23,41],⟨235,true,(37819/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [75,347,17,3,10,366,349],⟨258,true,(113803/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,8,false⟩) [85,51,347,29,4,15,18],⟨68,true,(161669/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [337,57,352,34,73,354],⟨17,false,(147607/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [337,57,352,34,375,377],⟨478,true,(2909/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [350,58,331,34,5,80,118],⟨79,false,(59207/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [89,53,44,41,25,356,352],⟨156,true,(68741/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,361,369],⟨569,true,(6307/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [95,387,114,51,84,337,35],⟨146,false,(521391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,4,9,true⟩) [95,387,114,51,93,97],⟨469,false,(264773/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [389,68,61,58,24,323,27],⟨127,true,(15581/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [389,68,61,58,357,386,37],⟨157,true,(142099/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [98,70,61,384,379,90],⟨247,false,(528313/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,5,true⟩) [98,70,61,384,367,381,43],⟨257,true,(119777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [373,382,67],⟨78,true,(6289/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [51,29,386],⟨135,true,(161741/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,391],⟨145,true,(328099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,387],⟨359,true,(19743/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [384,61,70],⟨489,true,(17443/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [372,387,69],⟨589,true,(171891/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [30,5,39,1,383],⟨139,true,(61981/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [24,13,396,6,25,12,72],⟨245,true,(74291/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [44,1,331,6,390,14,77],⟨126,true,(66269/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [359,35,70,24,376,34,87],⟨279,true,(61197/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [378,35,70,396,399,34,87],⟨579,true,(110311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [44,397,68,380,403,51,94],⟨269,true,(107577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [31,17,15,386,4,51,72],⟨568,true,(23277/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 3 9)) [1,70,400,394,5,345,78],⟨178,true,(129299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [384,34,407],⟨148,true,(315387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [349,405,69],⟨289,true,(83309/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,8))) [286,406,67],⟨578,true,(286181/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [75,386,17,3,73,388],⟨145,false,(153761/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,8,true⟩) [75,386,17,3,15,31,54],⟨358,true,(114077/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,3,true⟩) [411,57,391,34,84,395],⟨137,false,(357031/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [411,57,391,34,31,50,412],⟨378,true,(4197/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [89,53,44,41,25,395,391],⟨156,true,(137483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,397,404],⟨569,true,(1971/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [95,416,114,51,84,411,35],⟨146,false,(52139/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,4,9,true⟩) [95,416,114,51,93,97],⟨469,false,(105909/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [418,68,61,58,396,415,37],⟨157,true,(1421/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [51,29,415],⟨135,true,(323483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,419],⟨145,true,(3281/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,416],⟨359,true,(78973/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [406,416,69],⟨589,true,(85947/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [359,35,70,24,409,34,87],⟨279,true,(24479/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [410,35,70,421,423,34,87],⟨579,true,(13789/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [44,422,68,380,424,51,94],⟨269,true,(53789/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 4 6 8 9)) [69,314,398,51,59,412,95],⟨468,true,(57069/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [349,426,69],⟨289,true,(333237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [56,427,406],⟨458,true,(150123/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [411,57,419,34,408,429],⟨478,true,(93089/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [89,53,44,41,25,420,419],⟨156,true,(34371/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,422,425],⟨569,true,(157681/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [418,68,61,58,421,431,37],⟨157,true,(142101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [431,3,17],⟨16,true,(80871/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [75,431,17],⟨15,false,(441093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [51,29,431],⟨135,true,(80871/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [57,34,433],⟨145,true,(328101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,432],⟨359,true,(197433/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [430,61,70],⟨489,true,(279089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 6)) [406,432,69],⟨589,true,(343789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [410,35,70,437,440,34,87],⟨579,true,(110313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [31,17,15,431,4,51,72],⟨568,true,(93109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,9))) [61,57,441],⟨459,true,(296313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,8))) [286,442,67],⟨578,true,(143091/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,8,false⟩) [85,51,431,29,4,15,18],⟨68,true,(16167/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [411,57,433,34,73,435],⟨17,false,(295213/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [89,53,44,41,43,438,441],⟨569,true,(78841/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 6)) [373,445,67],⟨78,true,(402497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [51,114,447],⟨359,true,(394867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [30,5,39,1,446],⟨139,true,(123963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 3 9)) [1,70,450,448,5,414,78],⟨178,true,(1293/10000)⟩⟩]

def recordsRootppmpmpmpm : Array Endpoint := recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 352

theorem recordsRootppmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpm) : RecordsHold A recordsRootppmpmpmpm := by
  have hsigns := signsRootppmpmpmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmpmpm_sound S hp) (ancestorsRootppmpmpmpm_sound S hp) seedsRootppmpmpmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpmpmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpmpmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpmpmpm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppmpmpmpm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppmpmpmpm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 144) :=
    S.run_area hsigns h4 (ss := (stepsRootppmpmpmpm.drop 120).take 24) (by decide +kernel)
  have h6 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 168) :=
    S.run_area hsigns h5 (ss := (stepsRootppmpmpmpm.drop 144).take 24) (by decide +kernel)
  have h7 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 192) :=
    S.run_area hsigns h6 (ss := (stepsRootppmpmpmpm.drop 168).take 24) (by decide +kernel)
  have h8 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 216) :=
    S.run_area hsigns h7 (ss := (stepsRootppmpmpmpm.drop 192).take 24) (by decide +kernel)
  have h9 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 240) :=
    S.run_area hsigns h8 (ss := (stepsRootppmpmpmpm.drop 216).take 24) (by decide +kernel)
  have h10 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 264) :=
    S.run_area hsigns h9 (ss := (stepsRootppmpmpmpm.drop 240).take 24) (by decide +kernel)
  have h11 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 288) :=
    S.run_area hsigns h10 (ss := (stepsRootppmpmpmpm.drop 264).take 24) (by decide +kernel)
  have h12 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 312) :=
    S.run_area hsigns h11 (ss := (stepsRootppmpmpmpm.drop 288).take 24) (by decide +kernel)
  have h13 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 336) :=
    S.run_area hsigns h12 (ss := (stepsRootppmpmpmpm.drop 312).take 24) (by decide +kernel)
  have h14 : RecordsHold A (recordsThrough seedsRootppmpmpmpm stepsRootppmpmpmpm 352) :=
    S.run_area hsigns h13 (ss := (stepsRootppmpmpmpm.drop 336).take 16) (by decide +kernel)
  exact h14

def factorsRootppmpmpmpm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(1,5,4),7,2,4,false⟩,411,57,34,433,24,401,0⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((107261/250000),[1]),((93/1000),[1,5]),((-153761/250000),[1,9]),((-93/1000),[3,5]),((153761/250000),[3,9]),((93/1000),[4]),((-153761/250000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,5,4),7,4,5,true⟩,411,57,34,433,437,0,0⟩,[((-93/1000),[0,3]),((93/1000),[0,4]),((-130511/250000),[3,5]),((153761/250000),[3,9]),((130511/250000),[4]),((-153761/250000),[4,9]),((153761/250000),[5,8]),((-153761/250000),[8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,89,53,44,41,0,1,127⟩,[((-10551348387/200000000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((116901/200000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,5),6,0,2,false⟩,92,56,51,305,6,7,8⟩,[((-17748233798427/500000000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((-124013/1000000),[1,5]),((345847723639/500000000000),[1,7])]⟩,
   ⟨.endpoint (1,2,3) true 82,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,8) false 42,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) true 424,[((-24479/200000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 44,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (4,5,9) false 443,[((-296313/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 59,[((-279/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 25,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 30,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,5) false 436,[((-80871/250000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,4,9) true 35,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,8) true 10,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,6) true 14,[((-1743/15625),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,6) false 434,[((-80871/250000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (5,7,9) true 441,[((-110313/1000000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),76,0⟩,[((-107336895437755403/500000000000000000),[]),((-1135231703/4000000000),[0,1]),((1023/1000),[0,8]),((36302099/125000000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),342,434⟩,[((-21070372953/125000000000),[]),((-250957/500000),[0,6]),((1023/1000),[0,8]),((80871/250000),[6,9]),((-80871/250000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (3,6,5,0,2) true,(2,3,6),(0,2,3),(0,3,6),true,true,true,(1023/1000),121,6⟩,[((-31218665081/500000000000),[]),((-469493/1000000),[1,2]),((432611/500000),[1,7]),((-78889/500000),[2,6]),((78889/500000),[7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,1) true,(1,2,6),(1,2,9),(2,6,9),true,true,true,(1023/1000),402,83⟩,[((-19162002025691/250000000000000),[]),((156076161/500000000),[0,1]),((-222345161/500000000),[0,6]),((66269/500000),[0,12]),((289154839/500000000),[1,7]),((-445231/500000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppmpmpmpm : List Polynomial := factorsRootppmpmpmpm.map PhysicalFactor.polynomial

theorem factorsRootppmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpm) : ∀ p ∈ polynomialsRootppmpmpmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpmpmpm_sound S hp) (signsRootppmpmpmpm_sound S hp) (recordsRootppmpmpmpm_sound S hp)
  decide +kernel

def midRootppmpmpmpm : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(544477/1000000)),((182147/500000),(171459/200000)),((247069/1000000),(84319/125000)),((54463/250000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

def boxRootppmpmpmpm : Box := [((347/500),(175223/200000)),((210483/500000),(856839/1000000)),((93/250),(379071/500000)),((210483/500000),(856839/1000000)),((53073/500000),(301491/500000)),((75517/500000),(540109/1000000)),((95463/250000),(171459/200000)),((271433/1000000),(628441/1000000)),((142197/500000),(700031/1000000)),((56159/100000),(86261/100000)),((356243/500000),1),((54269/500000),(18673/31250)),((53073/500000),(227731/500000)),((420223/500000),1)]

def cutsRootppmpmpmpm : List Cut := [
   ⟨8,3,true,(26309/62500)⟩,
   ⟨9,7,false,(125693/200000)⟩,
   ⟨16,6,true,(369219/1000000)⟩,
   ⟨6,8,true,(115983/500000)⟩,
   ⟨12,5,false,(270081/500000)⟩,
   ⟨17,8,true,(59021/250000)⟩,
   ⟨15,7,true,(248901/1000000)⟩,
   ⟨18,1,true,(26309/62500)⟩,
   ⟨19,8,true,(118867/500000)⟩,
   ⟨20,8,true,(55873/200000)⟩,
   ⟨21,7,true,(129987/500000)⟩,
   ⟨22,6,true,(372041/1000000)⟩,
   ⟨0,8,false,(141041/200000)⟩,
   ⟨1,8,false,(700103/1000000)⟩,
   ⟨2,6,true,(186777/500000)⟩,
   ⟨3,7,true,(271433/1000000)⟩,
   ⟨5,11,false,(149479/250000)⟩,
   ⟨4,2,false,(379071/500000)⟩,
   ⟨11,9,true,(280783/500000)⟩,
   ⟨7,6,true,(47021/125000)⟩,
   ⟨12,5,false,(270061/500000)⟩,
   ⟨20,8,true,(56653/200000)⟩,
   ⟨5,1,false,(856839/1000000)⟩,
   ⟨5,11,false,(18673/31250)⟩,
   ⟨10,4,false,(301491/500000)⟩,
   ⟨7,6,true,(380543/1000000)⟩,
   ⟨18,3,false,(856839/1000000)⟩,
   ⟨20,8,true,(56827/200000)⟩,
   ⟨1,8,false,(700031/1000000)⟩,
   ⟨14,11,true,(54269/500000)⟩,
   ⟨13,0,false,(175223/200000)⟩,
   ⟨13,13,true,(420223/500000)⟩,
   ⟨8,3,true,(210483/500000)⟩,
   ⟨9,7,false,(628441/1000000)⟩,
   ⟨11,9,true,(56159/100000)⟩,
   ⟨7,6,true,(190781/500000)⟩,
   ⟨12,5,false,(540109/1000000)⟩,
   ⟨18,1,true,(210483/500000)⟩,
   ⟨20,8,true,(284339/1000000)⟩,
   ⟨7,6,true,(38179/100000)⟩,
   ⟨20,8,true,(8887/31250)⟩,
   ⟨7,6,true,(4773/12500)⟩,
   ⟨20,8,true,(142197/500000)⟩,
   ⟨7,6,true,(95463/250000)⟩]

theorem midRootppmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpm) : midRootppmpmpmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpmpmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpmpmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpmpm) : boxRootppmpmpmpm.Holds x := by
  have hb := midRootppmpmpmpm_sound S hp
  have hf := factorsRootppmpmpmpm_sound S hp
  have b0 : Box.Holds [((347/500),(175223/200000)),((26309/62500),(856839/1000000)),((93/250),(379071/500000)),((26309/62500),(856839/1000000)),((53073/500000),(301491/500000)),((75517/500000),(270061/500000)),((380543/1000000),(171459/200000)),((271433/1000000),(125693/200000)),((56827/200000),(700031/1000000)),((280783/500000),(86261/100000)),((356243/500000),1),((54269/500000),(18673/31250)),((53073/500000),(227731/500000)),((420223/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpmpmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(175223/200000)),((210483/500000),(856839/1000000)),((93/250),(379071/500000)),((210483/500000),(856839/1000000)),((53073/500000),(301491/500000)),((75517/500000),(540109/1000000)),((95463/250000),(171459/200000)),((271433/1000000),(628441/1000000)),((142197/500000),(700031/1000000)),((56159/100000),(86261/100000)),((356243/500000),1),((54269/500000),(18673/31250)),((53073/500000),(227731/500000)),((420223/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmpmpmpm.drop 32).take 12) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
