module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmmppp

/-! Exact signed and affine deductions for rootppmmmmmpppp. -/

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

def pathRootppmmmmmpppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true,Bracket.fact (4,6,8) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,7) true]

def inputRootppmmmmmpppp : Box := [((347/500),(219801/250000)),((104617/250000),(875661/1000000)),((93/250),(427053/500000)),((204847/500000),(875661/1000000)),((105773/1000000),(617011/1000000)),((132347/1000000),(599997/1000000)),((42637/100000),(171459/200000)),((349071/1000000),(430813/500000)),((31793/125000),(95161/125000)),((271159/1000000),(38759/50000)),((356243/500000),1),((21241/200000),(9588/15625)),((105773/1000000),(227731/500000)),((837167/1000000),1)]

theorem inputRootppmmmmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppp) : inputRootppmmmmmpppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))) (boxRootppmmmmmppp_sound S (scope_sound (earlier := pathRootppmmmmmppp) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmmpppp : List SignStep := [
   .box (0,6,9) true (17747503711/500000000000),
   .box (1,4,5) false (-35439501541/500000000000),
   .box (2,3,5) true (46306375977/500000000000),
   .box (3,5,9) false (6431807289/250000000000),
   .box (4,5,8) true (64181189639/1000000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (33939744699/50000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,0,6) false),
   .plucker ⟨4,1,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true)]

def tableRootppmmmmmpppp : List SFact := conclusions (initial ++ pathRootppmmmmmpppp) traceRootppmmmmmpppp

theorem signsRootppmmmmmpppp_checked :
    replaySigns inputRootppmmmmmpppp (initial ++ pathRootppmmmmmpppp) traceRootppmmmmmpppp = some tableRootppmmmmmpppp := by decide +kernel

theorem signsRootppmmmmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppp) : AllHold (SFact.Holds V) tableRootppmmmmmpppp :=
  S.stage_signs hp (inputRootppmmmmmpppp_sound S hp) signsRootppmmmmmpppp_checked

def seedsRootppmmmmmpppp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.ancestor ⟨17,true,(188873/1000000)⟩ 0,(188873/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 1,(78889/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 3,(156869/1000000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,7,8) false [5],(279/1000)),
   (.floor (1,2,3) true,(206018579/500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 4,(37697/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 5,(60101/500000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,8) false [6],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(98991/1000000)⟩ 6,(98991/1000000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 7,(121583/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 8,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [6],(279/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,8) true [6],(279/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 9,(59437/500000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(192471163461/250000000000)),
   (.cap (0,1,3) false .box,(219801/250000)),
   (.cap (0,1,4) false .box,(192471163461/250000000000)),
   (.cap (0,1,6) false .box,(37686859659/50000000000)),
   (.cap (0,1,8) false .box,(219801/250000)),
   (.cap (0,1,9) false .box,(50055501531/125000000000)),
   (.cap (0,2,6) true .box,(377246142393/500000000000)),
   (.cap (0,3,4) true .box,(105949229/125000000)),
   (.cap (0,3,9) true .box,(240163111/250000000)),
   (.cap (0,4,8) false .box,(95648844873/100000000000)),
   (.ancestor ⟨68,false,(780653/1000000)⟩ 10,(780653/1000000)),
   (.cap (1,2,6) true .box,(186595340669/250000000000)),
   (.cap (1,3,4) true .box,(293981421/500000000)),
   (.cap (1,3,9) true .box,(113164691/250000000)),
   (.cap (1,4,8) false .box,(164141831499/200000000000)),
   (.cap (2,3,4) true .box,(147256481511/250000000000)),
   (.cap (2,3,9) true .box,(84860667567/100000000000)),
   (.cap (2,4,8) false .box,(2292640653/3906250000)),
   (.cap (2,4,9) true .box,(24059/31250)),
   (.cap (2,8,9) true .box,(302113929/390625000)),
   (.cap (3,4,9) true .box,(503736156387/1000000000000)),
   (.cap (4,8,9) false .box,(708368537347/1000000000000))]

def ancestorsRootppmmmmmpppp : Array Endpoint := #[
   ⟨17,true,(188873/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨157,true,(98991/1000000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨489,true,(59437/500000)⟩,
   ⟨68,false,(780653/1000000)⟩]

theorem seedsRootppmmmmmpppp_checked :
    (seedsRootppmmmmmpppp.all (fun (b,v) => b.check inputRootppmmmmmpppp tableRootppmmmmmpppp ancestorsRootppmmmmmpppp v)) = true := by decide +kernel

private theorem ancestorRootppmmmmmppppValue0 :
    recordAt recordsRootppmmmmmppp 40 = (⟨17,true,(188873/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue1 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue3 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue4 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue5 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue6 :
    recordAt recordsRootppmmmmmppp 14 = (⟨157,true,(98991/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue7 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue8 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue9 :
    recordAt recordsGlobalFinal 140 = (⟨489,true,(59437/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppppValue10 :
    recordAt recordsRootppmmmmmppp 41 = (⟨68,false,(780653/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmmmmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppp) : RecordsHold A ancestorsRootppmmmmmpppp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · change (⟨17,true,(188873/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue0 ▸ (S.area_record (recordsRootppmmmmmppp_sound S (scope_sound (earlier := pathRootppmmmmmppp) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 40)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 144)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 141)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 124)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 126)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 137)
  · change (⟨157,true,(98991/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue6 ▸ (S.area_record (recordsRootppmmmmmppp_sound S (scope_sound (earlier := pathRootppmmmmmppp) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 14)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 134)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 127)
  · change (⟨489,true,(59437/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 140)
  · change (⟨68,false,(780653/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppppValue10 ▸ (S.area_record (recordsRootppmmmmmppp_sound S (scope_sound (earlier := pathRootppmmmmmppp) (later := pathRootppmmmmmpppp) (by decide +kernel) hp)) 41)

def stepsRootppmmmmmpppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [45,17,1],⟨37,false,(597331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [23,24,41],⟨156,true,(284991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,1,0,11,66],⟨15,true,(8591/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [14,9,17,3,45],⟨237,true,(73721/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [30,0,26,3,16,9,52],⟨127,true,(109469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,70,11,14,9,15,44],⟨357,true,(48349/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,30,19,5,2,69,52],⟨127,true,(116369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,4,68],⟨12,true,(5054/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [71,8,11],⟨37,true,(141349/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] false)) [46],⟨34,true,(252093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,8,4,1) [5,6,7] false)) [46],⟨48,true,(252093/1000000)⟩⟩,
   ⟨.support (.pentagon (3,7,1,9,4) false) [33,64],⟨379,true,(141617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,3,false⟩) [45,17,74,1,3,14],⟨237,true,(5967/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [66,71,11,8,2,19,26],⟨159,true,(19447/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [55,29,24,72,48,6,54],⟨78,false,(371351/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,2,9,false⟩) [58,38,25,20,16,62,63],⟨269,false,(337417/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [60,77,30,78,73,0,2],⟨17,true,(197323/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [60,77,30,78,60],⟨237,false,(61399/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,4,8,false⟩) [60,77,30,78,61,34,65],⟨478,false,(300139/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [81,43,30,29,15,67,79],⟨157,true,(60021/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [84,42,38,37,53,80],⟨68,false,(38759/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,7,8,true⟩) [84,42,38,37,84],⟨678,false,(207139/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [45,17,82],⟨37,false,(588881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [85,24,41],⟨156,true,(153021/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,82,0,11,88],⟨15,true,(140763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,72,11,14,74,15,44],⟨357,true,(97979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,30,19,5,2,78,52],⟨127,true,(116537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [73,35,14,12,3,24,45],⟨267,true,(94487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,4,90],⟨12,true,(326763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [91,8,11],⟨37,true,(283979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,3,false⟩) [45,17,95,82,3,14],⟨237,true,(5991/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [88,91,11,8,2,19,26],⟨159,true,(19459/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [55,93,24,92,48,6,86],⟨78,false,(29673/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [60,77,30,96,94,0,2],⟨17,true,(1583/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [81,43,30,93,15,89,97],⟨157,true,(122961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [84,42,38,37,53,98],⟨68,false,(193761/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [45,17,99],⟨37,false,(588329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [100,24,41],⟨156,true,(308961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,99,0,11,102],⟨15,true,(70491/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,92,11,14,95,15,44],⟨357,true,(49077/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,30,19,5,2,96,52],⟨127,true,(23319/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [94,35,14,12,3,24,45],⟨267,true,(94837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,4,104],⟨12,true,(163491/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [105,8,11],⟨37,true,(142077/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,3,false⟩) [45,17,109,99,3,14],⟨237,true,(149857/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [102,105,11,8,2,19,26],⟨159,true,(97299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [55,107,24,106,48,6,101],⟨78,false,(185449/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [60,77,30,110,108,0,2],⟨17,true,(197911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [81,43,30,107,15,103,111],⟨157,true,(61683/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [84,42,38,37,53,112],⟨68,false,(2422/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [45,109,113],⟨137,false,(397139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [45,17,113],⟨37,false,(588293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [114,24,41],⟨156,true,(154683/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,113,0,11,117],⟨15,true,(140997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,106,11,14,109,15,44],⟨357,true,(49091/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,30,19,5,2,110,52],⟨127,true,(116603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [108,35,14,12,3,24,45],⟨267,true,(4743/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,4,119],⟨12,true,(326997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [120,8,11],⟨37,true,(142091/500000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [33,116],⟨134,true,(170689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [125],⟨123,false,(829311/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,3,false⟩) [45,17,124,113,3,14],⟨237,true,(14987/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,2,true⟩) [47,24,12,113,44,50],⟨27,false,(670851/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [117,120,11,8,2,19,26],⟨159,true,(973/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,4,true⟩) [126,127,17,121,56,59],⟨347,false,(15813/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [55,122,24,121,48,6,115],⟨78,false,(370897/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [60,77,30,127,123,0,2],⟨17,true,(98957/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [81,43,30,122,15,118,129],⟨157,true,(61711/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,0,8,false⟩) [130,37,35,32,10,76,13],⟨68,true,(12301/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,3,true⟩) [130,37,35,32,59,83],⟨236,false,(248279/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [45,124,132],⟨137,false,(99277/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [45,17,132],⟨37,false,(58829/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [24,132,12],⟨16,true,(191957/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [133,24,41],⟨156,true,(154711/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,132,0,11,137],⟨15,true,(70499/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,121,11,14,124,15,44],⟨357,true,(49093/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 7 9)) [5,19,30,0,7,17,126],⟨79,true,(80151/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,30,19,5,2,127,52],⟨127,true,(29151/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [123,35,14,12,3,24,45],⟨267,true,(47431/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,4,140],⟨12,true,(163499/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [141,8,11],⟨37,true,(142093/500000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [33,136],⟨134,true,(170697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [147],⟨123,false,(829303/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,3,false⟩) [45,17,146,132,3,14],⟨237,true,(9367/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,2,false⟩) [137,141,11,8,44,14,143],⟨125,false,(4429/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,8,false⟩) [52,77,142,146,6,28,31],⟨278,true,(54447/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,4,true⟩) [148,149,17,143,56,59],⟨347,false,(253007/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [81,43,30,144,15,139,129],⟨157,true,(123429/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,0,3,false⟩) [152,37,35,32,75,146],⟨36,true,(49281/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,0,3,true⟩) [152,37,35,32,51,137],⟨36,false,(322079/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,3,7,false⟩) [152,37,35,32,152],⟨367,false,(160007/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,4,7,true⟩) [152,37,35,32,152],⟨467,false,(160007/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [153,24,41],⟨156,true,(309429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,143,11,14,146,15,44],⟨357,true,(98187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 7 9)) [5,19,30,0,7,17,148],⟨79,true,(10019/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [159,137,11],⟨35,false,(397103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [159,8,11],⟨37,true,(284187/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [44,15,4,140,160,26,30],⟨579,true,(10113/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [45,17,162,132,45],⟨17,false,(502017/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,1,3,false⟩) [45,17,162,132,45],⟨137,false,(397103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,1,9,false⟩) [45,17,162,132,49,57],⟨179,false,(150411/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,3,false⟩) [45,17,162,132,3,14],⟨237,true,(149873/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,3,6,true⟩) [137,159,11,8,155,156],⟨356,false,(122771/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [81,43,30,144,15,158,129],⟨157,true,(12343/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [159,17,169],⟨135,true,(314617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [169,24,41],⟨156,true,(30943/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [167,30,77],⟨239,true,(38449/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,6,9) 7)) [163,41,43],⟨569,true,(28713/100000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [33,165],⟨134,true,(170699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [174],⟨123,false,(829301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,7,false⟩) [45,170,8,140,132,137],⟨57,false,(73653/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [81,43,30,144,15,171,129],⟨157,true,(123431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [159,17,177],⟨135,true,(157309/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [177,24,41],⟨156,true,(309431/1000000)⟩⟩]

def recordsRootppmmmmmpppp : Array Endpoint := recordsThrough seedsRootppmmmmmpppp stepsRootppmmmmmpppp 114

theorem recordsRootppmmmmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppp) : RecordsHold A recordsRootppmmmmmpppp := by
  have hsigns := signsRootppmmmmmpppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmmpppp_sound S hp) (ancestorsRootppmmmmmpppp_sound S hp) seedsRootppmmmmmpppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmmpppp stepsRootppmmmmmpppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmmmpppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmmmmmpppp stepsRootppmmmmmpppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmmmmmpppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmmmmmpppp stepsRootppmmmmmpppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmmmmmpppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmmmmmpppp stepsRootppmmmmmpppp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppmmmmmpppp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppmmmmmpppp stepsRootppmmmmmpppp 114) :=
    S.run_area hsigns h3 (ss := (stepsRootppmmmmmpppp.drop 96).take 18) (by decide +kernel)
  exact h4

def factorsRootppmmmmmpppp : List PhysicalFactor := [
   ⟨.quadArea (0,2,7,9) false (.original (.scalar 128)) [5] 5 7 160 30,[((-931767/62500000),[]),((50747/250000),[1,13]),((467863/1000000),[8,13]),((-467863/1000000),[9,12])]⟩,
   ⟨.quadArea (3,6,7,0) true (.original (.scalar 155)) [5] 35 154 162 12,[((-4583133/500000000),[]),((-97579/500000),[2,6]),((97579/500000),[2,8]),((322079/500000),[6,9]),((97579/500000),[7]),((-322079/500000),[7,8]),((-97579/500000),[9])]⟩,
   ⟨.quadArea (4,9,1,8) true (.original (.scalar 65)) [6] 22 40 21 27,[((-5527641/500000000),[]),((-259368537347/1000000000000),[0,3]),((-449/1000),[0,10]),((708368537347/1000000000000),[0,12]),((259368537347/1000000000000),[3,13]),((449/1000),[10,13]),((-449/1000),[11,12]),((-259368537347/1000000000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,44,15,140,4,145,0,0⟩,[((169221163461/250000000000),[0,1]),((-192471163461/250000000000),[0,4]),((-192471163461/250000000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,137,159,11,8,0,0,132⟩,[((-93/1000),[0]),((58829/100000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.endpoint (2,3,4) true 59,[((-102743518489/250000000000),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,6) true 135,[((248279/500000),[]),((-1),[1,2]),(1,[1,7]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,6) false 168,[((122771/250000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,3,6) true 155,[((322079/500000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,7) false 164,[((502017/1000000),[]),((-1),[0,8])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 28,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,8) false 151,[((-54447/500000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,7,9) true 30,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (3,4,7) true 33,[((721/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,6) true 32,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) true 35,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (3,6,8) true 36,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 39,[((-279/1000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (4,6,7) false 37,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,8) true 38,[((-93/1000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (1,2,3) true 14,[((-206018579/500000000),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,5) false 15,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 17,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 18,[((-37697/250000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,5) false 178,[((-157309/500000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 20,[((-93/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,9) true 26,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,6) true 179,[((-309431/1000000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 24,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,7) true 5,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,7) true 162,[((-284187/1000000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 8,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 140,[((-70499/500000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 138,[((-191957/500000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 11,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 12,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,6,7) true 41,[((-93/1000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,6,9) true 173,[((-28713/100000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (7,3,4,9,1) true false (.original (.scalar 165)),[((-1023/1000),[0]),((625897/1000000),[0,8]),((397103/1000000),[0,12]),((-1023/1000),[2,12]),((-625897/1000000),[8,13]),((625897/1000000),[9,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (4,9,1,7,3) true true (.original (.scalar 152)),[((-258493/500000),[]),((258493/500000),[2,3]),((-258493/500000),[2,12]),((-1023/1000),[3,9]),((253007/500000),[3,13]),((1023/1000),[8]),((-1023/1000),[8,13]),((1023/1000),[9,12]),((-253007/500000),[12]),((258493/500000),[13])]⟩,
   ⟨.pentagon (6,4,9,1,7) true false (.original (.scalar 157)),[((1023/1000),[0,3]),((-351493/500000),[0,6]),((-160007/500000),[0,8]),((-1023/1000),[3,9]),((351493/500000),[6,9]),((-351493/500000),[7,8]),((1023/1000),[8])]⟩,
   ⟨.pentagon (2,7,9,1,5) true true (.original (.scalar 150)),[((-1023/1000),[0,1]),((1023/1000),[0,8]),((5801/10000),[1,5]),((4429/10000),[1,9]),((5801/10000),[4,9]),((-5801/10000),[5,8])]⟩,
   ⟨.pentagon (7,9,1,0,2) true true (.original (.scalar 128)),[((-352149/1000000),[1,9]),((352149/1000000),[1,13]),((670851/1000000),[8,13]),((-670851/1000000),[9,12])]⟩,
   ⟨.pentagon (9,1,0,2,7) true false (.original (.scalar 166)),[((-1023/1000),[0,1]),((1023/1000),[0,8]),((150411/500000),[1,9]),((361089/500000),[1,13]),((-361089/500000),[8,13]),((361089/500000),[9,12])]⟩,
   ⟨.pentagon (5,0,2,8,3) true false (.original (.scalar 161)),[((625897/1000000),[2,4]),((397103/1000000),[2,10]),((-625897/1000000),[4,11]),((-625897/1000000),[5]),((625897/1000000),[5,10]),((-397103/1000000),[11])]⟩,
   ⟨.pentagon (6,7,0,2,8) true false (.original (.scalar 87)),[((304361/500000),[1,7]),((-1023/1000),[1,9]),((207139/500000),[1,11]),((304361/500000),[6,11]),((-304361/500000),[7,10]),((-1023/1000),[8,11]),((1023/1000),[9,10])]⟩,
   ⟨.pentagon (9,1,0,3,4) true true (.original (.scalar 64)),[((-1023/1000),[0]),((519263843613/1000000000000),[0,3]),((503736156387/1000000000000),[0,12]),((-1023/1000),[2,12]),((-519263843613/1000000000000),[3,13]),((519263843613/1000000000000),[12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (7,9,1,0,5) true true (.original (.scalar 176)),[((-182097/250000),[4,9]),((182097/250000),[4,13]),((182097/250000),[5,8]),((-182097/250000),[5,12]),((73653/250000),[8,13]),((-73653/250000),[9,12])]⟩,
   ⟨.relation (.quad (0,2,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.relation (.quad (0,3,6,7) [5] false) true,[((-449/1000),[]),((-1),[2,6]),(1,[6,9]),(1,[7]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (1,7,3,4) [6] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[2,3]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.relation (.quad (1,5,8,3) [7] false) true,[((-449/1000),[]),(1,[0]),((-1),[0,4]),(1,[2,10]),(1,[4,11]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,7,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,9]),((-1),[8]),(1,[8,11]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,7) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,13]),((-1),[8,13]),((-1),[9]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.quadSupport (7,0,8,6) false (.original (.scalar 131)) [5] (.standard 0),[((370897/500000),[6,9]),((-2697/5000),[6,11]),((-370897/500000),[7,8]),((2697/5000),[7,10]),((2697/5000),[8,11]),((-2697/5000),[9,10])]⟩,
   ⟨.quadSupport (1,2,3,9) false (.original (.scalar 175)) [7] (.opposite [] [7] (149/20)),[((-13857/20000),[0]),((-136451/1000000),[0,1]),((829301/1000000),[0,12]),((136451/1000000),[1,13]),((-13857/20000),[2,12]),((13857/20000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,3,6,7) [5] true (.standard 0),(0,3,7),(0,3,6),(0,6,7),true,true,true,(2697/5000),137,154⟩,[((-2899151949/50000000000),[]),((-58829/100000),[2,6]),((220419/500000),[2,8]),((2697/5000),[6,9]),((58829/100000),[7]),((-2697/5000),[7,8]),((-220419/500000),[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),128,145⟩,[((-109683467649/500000000000),[]),((-352149/1000000),[0,1]),((1023/1000),[0,8]),((163499/500000),[1,9])]⟩]

def polynomialsRootppmmmmmpppp : List Polynomial := factorsRootppmmmmmpppp.map PhysicalFactor.polynomial

theorem factorsRootppmmmmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppp) : ∀ p ∈ polynomialsRootppmmmmmpppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmmpppp_sound S hp) (signsRootppmmmmmpppp_sound S hp) (recordsRootppmmmmmpppp_sound S hp)
  decide +kernel

def midRootppmmmmmpppp : Box := [((347/500),(219801/250000)),((104617/250000),(875661/1000000)),((93/250),(427053/500000)),((204847/500000),(875661/1000000)),((105773/1000000),(617011/1000000)),((132347/1000000),(599997/1000000)),((42637/100000),(171459/200000)),((349071/1000000),(430813/500000)),((31793/125000),(95161/125000)),((271159/1000000),(38759/50000)),((356243/500000),1),((21241/200000),(9588/15625)),((105773/1000000),(227731/500000)),((837167/1000000),1)]

def boxRootppmmmmmpppp : Box := [((347/500),(219801/250000)),((104617/250000),(875661/1000000)),((93/250),(427053/500000)),((204847/500000),(875661/1000000)),((100501/500000),(150697/250000)),((41943/250000),(16067/31250)),((23331/50000),(171459/200000)),((104423/250000),(430813/500000)),((54307/200000),(649039/1000000)),((192599/500000),(765157/1000000)),((356243/500000),1),((21241/200000),(9588/15625)),((105773/1000000),(227731/500000)),((837167/1000000),1)]

def cutsRootppmmmmmpppp : List Cut := [
   ⟨36,4,true,(16037/100000)⟩,
   ⟨37,6,true,(21833/50000)⟩,
   ⟨31,9,true,(39827/125000)⟩,
   ⟨9,8,false,(90421/125000)⟩,
   ⟨30,9,false,(765509/1000000)⟩,
   ⟨34,5,true,(152657/1000000)⟩,
   ⟨38,4,true,(10763/62500)⟩,
   ⟨25,5,false,(70033/125000)⟩,
   ⟨29,5,false,(102947/200000)⟩,
   ⟨41,6,true,(455481/1000000)⟩,
   ⟨33,9,true,(189401/500000)⟩,
   ⟨18,8,false,(324963/500000)⟩,
   ⟨63,7,true,(207673/500000)⟩,
   ⟨64,8,true,(135741/500000)⟩,
   ⟨4,4,true,(100501/500000)⟩,
   ⟨30,9,false,(765157/1000000)⟩,
   ⟨34,5,true,(41943/250000)⟩,
   ⟨29,5,false,(16067/31250)⟩,
   ⟨41,6,true,(23331/50000)⟩,
   ⟨33,9,true,(192589/500000)⟩,
   ⟨18,8,false,(649039/1000000)⟩,
   ⟨63,7,true,(104423/250000)⟩,
   ⟨64,8,true,(54307/200000)⟩,
   ⟨3,4,false,(150697/250000)⟩,
   ⟨33,9,true,(192599/500000)⟩]

theorem midRootppmmmmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppp) : midRootppmmmmmpppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmmpppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmmpppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppp) : boxRootppmmmmmpppp.Holds x := by
  have hb := midRootppmmmmmpppp_sound S hp
  have hf := factorsRootppmmmmmpppp_sound S hp
  have b0 : Box.Holds [((347/500),(219801/250000)),((104617/250000),(875661/1000000)),((93/250),(427053/500000)),((204847/500000),(875661/1000000)),((100501/500000),(150697/250000)),((41943/250000),(16067/31250)),((23331/50000),(171459/200000)),((104423/250000),(430813/500000)),((54307/200000),(649039/1000000)),((192599/500000),(765157/1000000)),((356243/500000),1),((21241/200000),(9588/15625)),((105773/1000000),(227731/500000)),((837167/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmmpppp.drop 0).take 25) (by decide +kernel)
  exact b0

def combinationRootppmmmmmpppp : Combination := ⟨[.coordinate 7 false,.coordinate 10 false,.coordinate 13 false,.coordinate 0 true,.coordinate 6 true,.coordinate 8 true,.coordinate 10 true,.coordinate 0 false,.coordinate 2 false,.physical 44,.physical 42,.coordinate 1 true,.coordinate 9 false,.coordinate 2 true,.coordinate 3 true,.coordinate 4 true,.coordinate 1 false,.coordinate 3 false,.coordinate 8 false,.coordinate 11 true,.coordinate 12 true,.coordinate 4 false,.coordinate 6 false,.coordinate 7 true,.coordinate 13 true,.coordinate 5 true,.physical 43,.coordinate 11 false,.coordinate 5 false,.coordinate 9 true,.coordinate 12 false,.physical 32,.physical 35,.physical 11,.physical 5,.physical 21,.physical 24,.physical 26,.physical 22,.physical 17,.physical 15,.physical 27,.physical 6,.physical 12,.physical 14,.physical 28,.physical 39,.physical 13,.physical 7,.physical 23,.physical 19,.physical 30,.physical 16,.physical 20,.physical 34,.physical 38,.physical 8,.physical 40,.physical 55,.physical 0,.physical 56,.physical 1,.physical 61,.physical 62,.physical 57,.physical 58,.physical 2,.physical 59,.physical 60,.physical 10,.physical 53,.physical 49,.physical 50,.physical 54,.physical 51,.physical 52,.physical 48,.physical 45,.physical 46,.physical 47],
   [(569,[0,1]),
    (2896,[2,2]),
    (111,[1,3,4]),
    (217,[1,3,5]),
    (15,[2,3,5]),
    (201,[1,3,6]),
    (5,[2,3,7]),
    (38,[1,3,8]),
    (361,[0,1,3]),
    (1,[3,9,10]),
    (111,[1,7,11]),
    (219,[1,8,11]),
    (1967,[2,11,12]),
    (595,[1,13,13]),
    (2984,[2,13,14]),
    (311,[7,13,15]),
    (15,[12,13,15]),
    (3289,[5,13,16]),
    (276,[5,13,17]),
    (97,[5,13,18]),
    (148,[13,16,19]),
    (171,[13,18,19]),
    (931,[1,13,19]),
    (6766,[7,13,20]),
    (1045,[12,13,20]),
    (4572,[2,13,20]),
    (740,[1,7,13]),
    (1029,[0,13,17]),
    (5,[1,13,21]),
    (513,[1,13,22]),
    (9,[12,13,18]),
    (276,[1,13,18]),
    (2325,[2,13,18]),
    (107,[1,12,13]),
    (375,[1,1,13]),
    (244,[2,14,19]),
    (1270,[2,7,14]),
    (5,[2,14,17]),
    (101,[2,12,14]),
    (256,[2,15,23]),
    (590,[0,5,15]),
    (436,[7,15,20]),
    (133,[10,15,24]),
    (479,[1,8,15]),
    (130,[8,10,15]),
    (140,[2,12,15]),
    (35,[1,9,15]),
    (51,[4,25,26]),
    (165,[5,25,26]),
    (140,[12,20,25]),
    (30,[10,20,25]),
    (197,[7,22,25]),
    (67,[7,10,25]),
    (256,[2,22,25]),
    (248,[10,12,25]),
    (49,[2,4,5]),
    (409,[2,4,19]),
    (184,[4,7,20]),
    (162,[4,10,24]),
    (447,[2,4,7]),
    (77,[4,8,10]),
    (36,[2,4,12]),
    (114,[4,10,27]),
    (85,[4,9,10]),
    (926,[7,20,23]),
    (248,[7,10,23]),
    (731,[2,5,5]),
    (1354,[2,5,17]),
    (161,[5,10,28]),
    (49,[0,5,10]),
    (59,[1,5,9]),
    (727,[2,5,9]),
    (4,[19,22,29]),
    (36,[0,20,29]),
    (47,[7,22,29]),
    (1173,[2,16,29]),
    (4,[0,1,29]),
    (89,[10,12,29]),
    (60,[1,6,9]),
    (1085,[19,19,22]),
    (569,[12,19,20]),
    (476,[7,16,19]),
    (196,[7,17,19]),
    (202,[7,19,21]),
    (777,[7,18,19]),
    (633,[16,19,22]),
    (422,[19,21,22]),
    (508,[19,22,26]),
    (1085,[0,1,19]),
    (448,[2,18,19]),
    (155,[10,19,27]),
    (9025,[7,7,20]),
    (46,[7,20,28]),
    (2069,[7,18,20]),
    (3529,[7,12,20]),
    (2640,[2,7,20]),
    (561,[7,10,20]),
    (67,[2,12,20]),
    (3645,[7,10,24]),
    (1200,[10,16,24]),
    (791,[8,10,24]),
    (45,[10,17,24]),
    (409,[0,1,24]),
    (767,[10,18,24]),
    (121,[1,12,24]),
    (529,[1,10,24]),
    (254,[10,24,27]),
    (672,[2,10,24]),
    (1044,[7,7,17]),
    (67,[7,7,21]),
    (65,[7,7,10]),
    (1149,[7,10,16]),
    (51,[7,21,22]),
    (4888,[2,7,18]),
    (1629,[7,10,18]),
    (777,[1,7,12]),
    (3177,[7,10,12]),
    (418,[1,7,10]),
    (184,[2,16,28]),
    (290,[1,12,16]),
    (1865,[2,2,16]),
    (50,[8,10,17]),
    (1533,[8,10,12]),
    (148,[8,10,27]),
    (67,[2,17,28]),
    (408,[0,2,17]),
    (99,[1,12,17]),
    (422,[0,1,21]),
    (62,[1,12,21]),
    (248,[0,10,28]),
    (99,[1,18,28]),
    (221,[10,28,30]),
    (113,[2,22,26]),
    (36,[0,10,12]),
    (148,[0,1,9]),
    (89,[2,12,18]),
    (767,[10,12,18]),
    (67,[2,2,18]),
    (151,[10,12,27]),
    (529,[10,27,30]),
    (899,[9,10,30]),
    (5,[2,26,26]),
    (190,[31]),
    (72,[3,31]),
    (202,[25,31]),
    (348,[5,31]),
    (117,[6,31]),
    (155,[19,31]),
    (978,[22,31]),
    (70,[12,31]),
    (231,[2,31]),
    (1897,[32]),
    (436,[15,32]),
    (22,[4,32]),
    (111,[23,32]),
    (4558,[29,32]),
    (7915,[7,32]),
    (988,[28,32]),
    (1445,[18,32]),
    (436,[27,32]),
    (488,[29,33]),
    (1,[7,33]),
    (117,[1,33]),
    (12,[1,34]),
    (255,[2,35]),
    (260,[1,36]),
    (6766,[13,37]),
    (67,[25,37]),
    (162,[4,37]),
    (815,[23,37]),
    (436,[19,37]),
    (3804,[24,37]),
    (1111,[7,37]),
    (2121,[18,37]),
    (10000,[12,37]),
    (248,[23,38]),
    (57,[5,38]),
    (202,[19,38]),
    (67,[7,38]),
    (51,[22,38]),
    (1264,[12,38]),
    (931,[19,39]),
    (164,[17,39]),
    (422,[21,39]),
    (2268,[29,40]),
    (5988,[7,40]),
    (1378,[1,40]),
    (111,[1,41]),
    (50,[1,42]),
    (60,[2,43]),
    (448,[11,44]),
    (1153,[14,44]),
    (717,[4,44]),
    (2324,[0,44]),
    (876,[25,45]),
    (1498,[5,45]),
    (6444,[2,45]),
    (1200,[15,46]),
    (211,[25,46]),
    (49,[20,46]),
    (717,[7,46]),
    (3770,[47]),
    (383,[15,47]),
    (49,[4,47]),
    (89,[29,47]),
    (1913,[7,47]),
    (1045,[8,47]),
    (1016,[28,47]),
    (36,[0,47]),
    (767,[18,47]),
    (569,[27,47]),
    (2537,[2,47]),
    (99,[1,48]),
    (2837,[11,49]),
    (2111,[14,49]),
    (883,[15,49]),
    (553,[25,49]),
    (1022,[4,49]),
    (47,[23,49]),
    (5503,[18,49]),
    (335,[1,49]),
    (2007,[2,49]),
    (809,[50]),
    (3205,[13,50]),
    (767,[5,50]),
    (155,[19,50]),
    (851,[24,50]),
    (6046,[7,50]),
    (248,[28,50]),
    (89,[12,50]),
    (1154,[1,50]),
    (363,[13,51]),
    (213,[14,51]),
    (1022,[5,51]),
    (559,[2,51]),
    (363,[3,52]),
    (877,[4,52]),
    (2617,[5,52]),
    (2617,[21,52]),
    (538,[28,52]),
    (9,[12,52]),
    (425,[27,52]),
    (1372,[53]),
    (361,[3,53]),
    (4,[29,53]),
    (155,[19,53]),
    (445,[24,53]),
    (1252,[18,53]),
    (148,[9,53]),
    (3039,[4,54]),
    (538,[23,54]),
    (311,[7,54]),
    (130,[16,54]),
    (92,[17,54]),
    (1351,[18,54]),
    (553,[13,55]),
    (1417,[4,55]),
    (79,[23,55]),
    (948,[24,55]),
    (1016,[7,55]),
    (133,[16,55]),
    (89,[17,55]),
    (828,[18,55]),
    (79,[12,55]),
    (238,[1,56]),
    (2162,[57]),
    (248,[3,57]),
    (538,[13,57]),
    (99,[6,57]),
    (256,[24,57]),
    (828,[18,57]),
    (79,[12,57]),
    (59,[1,58]),
    (279,[10,59]),
    (753,[13,60]),
    (579,[19,60]),
    (5988,[7,60]),
    (167,[16,60]),
    (1639,[17,60]),
    (877,[22,60]),
    (22,[10,61]),
    (93,[10,62]),
    (399,[10,63]),
    (2983,[5,64]),
    (35,[1,65]),
    (1178,[10,66]),
    (595,[13,67]),
    (1252,[4,67]),
    (777,[7,67]),
    (398,[16,67]),
    (1202,[17,67]),
    (161,[21,67]),
    (383,[15,68]),
    (748,[27,69]),
    (492,[10,70]),
    (914,[10,71]),
    (1070,[10,72]),
    (344,[10,73]),
    (55,[1,74]),
    (59,[2,75]),
    (1433,[2,76]),
    (116,[10,77]),
    (8844,[2,78]),
    (49,[10,79])]⟩

theorem terminalRootppmmmmmpppp_checked : combinationRootppmmmmmpppp.check polynomialsRootppmmmmmpppp boxRootppmmmmmpppp = true := by decide +kernel

theorem caseRootppmmmmmpppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmmmpppp) : False :=
  Combination.false_of_check (boxRootppmmmmmpppp_sound S hp) (factorsRootppmmmmmpppp_sound S hp) terminalRootppmmmmmpppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
