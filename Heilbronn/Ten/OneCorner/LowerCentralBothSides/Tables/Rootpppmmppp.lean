module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmpp

/-! Exact signed and affine deductions for rootpppmmppp. -/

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

def pathRootpppmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) true,Bracket.fact (5,6,7) true,Bracket.fact (1,6,7) true]

def inputRootpppmmppp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((118409/1000000),(217331/500000)),((24039/100000),(599997/1000000)),((717371/1000000),(171459/200000)),((221087/1000000),(364493/500000)),((42837/200000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(262357/500000)),((10571/100000),(284719/1000000)),((52299/62500),1)]

theorem inputRootpppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppp) : inputRootpppmmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp))) (boxRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppp) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmppp : List SignStep := [
   .box (0,4,6) false (-476697201/6250000000),
   .box (0,5,8) false (7099840891/125000000000),
   .box (0,5,9) true (71747789187/1000000000000),
   .box (0,6,9) true (-39272840993/100000000000),
   .box (0,7,9) true (1327497511/20000000000),
   .box (1,4,5) false (7273504387/1000000000000),
   .box (2,3,5) true (-35307494169/250000000000),
   .box (2,4,5) true (-3381/125000),
   .box (2,5,6) false (-1094098803/1000000000000),
   .box (2,6,7) true (86762927267/1000000000000),
   .box (3,5,9) false (-40186902143/500000000000),
   .box (4,5,6) true (1284084099/500000000000),
   .box (4,5,8) true (-10572103571/125000000000),
   .box (5,6,9) true (57701386337/1000000000000),
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 9 1 true ⟨(2,5,6),[],1,Bracket.fact (5,6,1) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (5,3,0) false⟩,
   .extreme 0 2 true ⟨(4,5,6),[],0,Bracket.fact (5,6,0) false⟩,
   .extreme 9 1 true ⟨(5,6,7),[],1,Bracket.fact (7,5,1) false⟩,
   .extreme 2 8 true ⟨(5,6,9),[],8,Bracket.fact (5,6,8) false⟩,
   .extreme 8 3 true ⟨(5,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨5,1,6,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,3,9) true),
   .capacity ⟨(3,5,8),[6],7,Bracket.fact (3,5,7) false⟩ true (68236024991/100000000000) .box,
   .plucker ⟨3,0,2,5,7⟩ (Bracket.fact (3,0,7) false)]

def tableRootpppmmppp : List SFact := conclusions (initial ++ pathRootpppmmppp) traceRootpppmmppp

theorem signsRootpppmmppp_checked :
    replaySigns inputRootpppmmppp (initial ++ pathRootpppmmppp) traceRootpppmmppp = some tableRootpppmmppp := by decide +kernel

theorem signsRootpppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppp) : AllHold (SFact.Holds V) tableRootpppmmppp :=
  S.stage_signs hp (inputRootpppmmppp_sound S hp) signsRootpppmmppp_checked

def seedsRootpppmmppp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,6) false,(378917514313/1000000000000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(20194595177/100000000000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.floor (0,2,5) true,(1109904669/10000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(2414697129/6250000000)),
   (.cost (0,3,9) true [5,7],(347/500)),
   (.cost (0,4,5) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,9) true [5,7],(347/500)),
   (.floor (0,8,9) true,(223400419829/500000000000)),
   (.floor (1,2,3) true,(3502623967/7812500000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨135,true,(33627/200000)⟩ 1,(33627/200000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 2,(60101/500000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 3,(121673/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 4,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(295499/1000000)⟩ 5,(295499/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 6,(60101/500000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 7,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 8,(18341/125000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.ancestor ⟨359,true,(305719/1000000)⟩ 9,(305719/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨459,true,(119389/1000000)⟩ 10,(119389/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(3131054843/12500000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,6) true .box,(320549359427/500000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95376382023/100000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (0,6,9) true .box,(83392389323/100000000000)),
   (.cap (1,2,3) true .box,(87975953829/100000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(3533163199/6250000000)),
   (.cap (1,3,4) true .box,(1723950697/3125000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,3,9) true .box,(3887922193/7812500000)),
   (.cap (1,4,6) false .box,(4264653337/6250000000)),
   (.cap (2,3,5) true .box,(741859230087/1000000000000)),
   (.cap (2,3,8) false .box,(4166418429/10000000000)),
   (.cap (2,3,9) true .box,(212871051/250000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,5,6) false .box,(27472850971/50000000000)),
   (.ancestor ⟨269,false,(635019/1000000)⟩ 11,(635019/1000000)),
   (.cap (3,5,9) false .box,(677784686441/1000000000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (5,6,9) true .box,(70933734383/125000000000))]

def ancestorsRootpppmmppp : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨135,true,(33627/200000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨145,true,(121673/1000000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨235,true,(295499/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨359,true,(305719/1000000)⟩,
   ⟨459,true,(119389/1000000)⟩,
   ⟨269,false,(635019/1000000)⟩]

theorem seedsRootpppmmppp_checked :
    (seedsRootpppmmppp.all (fun (b,v) => b.check inputRootpppmmppp tableRootpppmmppp ancestorsRootpppmmppp v)) = true := by decide +kernel

private theorem ancestorRootpppmmpppValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue1 :
    recordAt recordsRootpppmmpp 52 = (⟨135,true,(33627/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue2 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue3 :
    recordAt recordsGlobalFinal 133 = (⟨145,true,(121673/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue4 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue5 :
    recordAt recordsRootpppmmpp 113 = (⟨235,true,(295499/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue6 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue7 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue8 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue9 :
    recordAt recordsRootpppmmpp 101 = (⟨359,true,(305719/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue10 :
    recordAt recordsGlobalFinal 139 = (⟨459,true,(119389/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmpppValue11 :
    recordAt recordsRootpppmmpp 106 = (⟨269,false,(635019/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppp) : RecordsHold A ancestorsRootpppmmppp := by
  intro i hi
  have h : i < 12 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp)) 135)
  · change (⟨135,true,(33627/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue1 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppp) (by decide +kernel) hp)) 52)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp)) 137)
  · change (⟨145,true,(121673/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp)) 133)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp)) 131)
  · change (⟨235,true,(295499/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue5 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppp) (by decide +kernel) hp)) 113)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp)) 136)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp)) 132)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp)) 127)
  · change (⟨359,true,(305719/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue9 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppp) (by decide +kernel) hp)) 101)
  · change (⟨459,true,(119389/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppp) (by decide +kernel) hp)) 139)
  · change (⟨269,false,(635019/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmpppValue11 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppp) (by decide +kernel) hp)) 106)

def stepsRootpppmmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,4) 5)) [22,11,1],⟨14,true,(307673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [48,11,13],⟨49,true,(305389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,6,8,9⟩)) [28,4,29,3,55],⟨189,true,(6437/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [31,39,32,37,73],⟨256,true,(11031/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [35,43,32,45,71],⟨369,true,(5013/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,81,42,9,61],⟨249,true,(129943/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,6,7⟩)) [40,14,9,52,76],⟨79,true,(158219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [35,52,40,84,76],⟨379,true,(14999/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 6 8 9)) [53,5,15,32,14,34,73],⟨68,true,(4583/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [53,16,82,32,29,34,73],⟨168,true,(12127/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 6 9)) [29,7,14,18,4,83,55],⟨259,true,(70117/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 2 4 5)) [6,45,11,35,7,42,61],⟨245,true,(226489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [32,83,43],⟨235,true,(29631/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [87,44,50],⟨359,true,(38249/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [80],⟨12,true,(307673/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,9,false⟩) [54,18,7,1,81,24,85],⟨459,true,(138589/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,18,7,1,86,30,40],⟨579,true,(100839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,9),5,2,4,true⟩) [62,95,13,11,58,74],⟨245,false,(190257/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,9),5,2,8,false⟩) [62,95,13,11,8,36,41],⟨258,true,(102727/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [68,47,89,20,18,92,98],⟨256,true,(29913/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [70,49,27,23,18,91,99],⟨257,true,(57413/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [71,43,99,32,64,18],⟨126,false,(647527/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [71,43,99,32,73,90],⟨269,false,(31021/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [71,43,99,32,35,93],⟨369,true,(125359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [73,103,39,32,64,21],⟨136,false,(241139/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [73,103,39,32,65,67,24],⟨146,false,(665829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [73,87,40,33,18,19,26],⟨157,true,(50603/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [73,87,40,33,72,78],⟨378,false,(603681/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,9,true⟩) [102,52,40,38,9,14],⟨79,true,(161943/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [102,52,40,38,35,103],⟨379,true,(6141/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [107,51,47,46,92,100,98],⟨256,true,(134413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [78,53,103,47,5,8,9],⟨26,true,(903/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,110,43],⟨235,true,(320413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [109,44,96],⟨359,true,(316659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [35,43,32,113,71],⟨369,true,(15837/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [35,52,40,114,102],⟨379,true,(123021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 6 9)) [29,7,14,18,4,110,55],⟨259,true,(143207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [52,112,40,43,39,44,77],⟨267,true,(95007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 2 4 5)) [6,113,11,35,7,42,61],⟨245,true,(46357/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,117,46],⟨237,true,(281007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [40,117,52],⟨269,true,(281007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [115,44,96],⟨359,true,(15843/50000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [29,104],⟨139,true,(147469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,18,7,1,108,30,40],⟨579,true,(101287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [105,49,27,23,18,118,110],⟨257,true,(118169/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [71,43,110,32,73,116],⟨269,false,(620047/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [71,43,110,32,35,121],⟨369,true,(63361/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [73,126,120,32,64,122],⟨136,false,(477227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [73,126,120,32,65,67,24],⟨146,false,(665057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [73,115,40,119,72,78],⟨378,false,(301289/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,9,true⟩) [125,52,40,117,9,14],⟨79,true,(4051/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [125,52,40,117,35,126],⟨379,true,(61549/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [129,51,47,46,112,124,98],⟨256,true,(138707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,132,43],⟨235,true,(324707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [131,44,123],⟨359,true,(63477/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [35,43,32,134,71],⟨369,true,(126787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [35,52,40,135,125],⟨379,true,(30777/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 6 9)) [29,7,14,18,4,132,55],⟨259,true,(17967/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [52,133,40,43,120,44,77],⟨267,true,(95871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 2 4 5)) [6,134,11,35,7,42,61],⟨245,true,(232137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,138,46],⟨237,true,(281871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [40,138,52],⟨269,true,(281871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [136,44,123],⟨359,true,(63479/200000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [29,127],⟨139,true,(148847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,18,7,1,130,30,40],⟨579,true,(50649/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [128,49,27,23,18,139,132],⟨257,true,(1857/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [71,43,132,32,73,137],⟨269,false,(619981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [71,43,132,32,35,142],⟨369,true,(126789/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [73,147,141,32,64,143],⟨136,false,(476183/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [73,147,141,32,65,67,24],⟨146,false,(166181/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [73,136,40,140,72,78],⟨378,false,(301273/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,9,true⟩) [146,52,40,138,9,14],⟨79,true,(162057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [146,52,40,138,35,147],⟨379,true,(61561/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [150,51,47,46,133,145,98],⟨256,true,(34869/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,153,43],⟨235,true,(81369/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [152,44,144],⟨359,true,(15871/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [35,43,32,155,71],⟨369,true,(15849/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 6 9)) [29,7,14,18,4,153,55],⟨259,true,(143831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [52,154,40,43,141,44,77],⟨267,true,(19219/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 2 4 5)) [6,155,11,35,7,42,61],⟨245,true,(116077/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,158,46],⟨237,true,(56419/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [40,158,52],⟨269,true,(56419/200000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [29,148],⟨139,true,(149131/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,18,7,1,151,30,40],⟨579,true,(1013/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [149,49,27,23,18,159,153],⟨257,true,(118971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [71,43,153,32,73,157],⟨269,false,(619969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [73,156,161,32,64,162],⟨136,false,(475921/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [73,156,161,32,65,67,24],⟨146,false,(332319/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,9,false⟩) [73,156,161,32,66,69],⟨169,false,(9623/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [73,152,40,160,72,78],⟨378,false,(602541/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,9,true⟩) [165,52,40,158,9,14],⟨79,true,(8103/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [165,52,40,158,35,156],⟨379,true,(30781/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [169,51,47,46,154,164,98],⟨256,true,(69807/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,172,43],⟨235,true,(162807/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [171,44,163],⟨359,true,(19839/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,7,9⟩)) [27,14,2,52,168],⟨67,true,(10369/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 6 9)) [29,7,14,18,4,172,55],⟨259,true,(17981/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [52,173,40,43,161,44,77],⟨267,true,(19229/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 2 4 5)) [6,174,11,35,7,42,61],⟨245,true,(46431/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,177,46],⟨237,true,(56429/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [40,177,52],⟨269,true,(56429/200000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [29,166],⟨139,true,(149203/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,18,7,1,170,30,40],⟨579,true,(101301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [56,25,12,1,175,27,51],⟨567,true,(109199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [167,49,27,23,18,178,172],⟨257,true,(118993/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [71,43,172,32,73,176],⟨269,false,(309983/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [73,156,180,32,64,181],⟨136,false,(475861/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [73,156,180,32,65,67,24],⟨146,false,(664619/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,9,false⟩) [73,156,180,32,66,69],⟨169,false,(240573/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [73,171,40,179,72,78],⟨378,false,(30127/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,2,true⟩) [185,52,40,177,59,60],⟨27,false,(711763/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [185,52,40,177,35,156],⟨379,true,(197/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [189,51,47,46,173,184,98],⟨256,true,(139639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,192,43],⟨235,true,(325639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [191,44,182],⟨359,true,(158713/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [35,43,32,194,71],⟨369,true,(126793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [52,193,40,43,180,44,77],⟨267,true,(19231/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 2 4 5)) [6,194,11,35,7,42,61],⟨245,true,(58039/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,196,46],⟨237,true,(56431/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [40,196,52],⟨269,true,(56431/200000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [29,186],⟨139,true,(149219/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [54,18,7,1,14,29,199],⟨569,true,(329263/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [187,49,27,23,18,197,192],⟨257,true,(59499/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,1,false⟩) [188,52,30,27,55,57],⟨17,false,(127767/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [188,52,30,27,94,111,9],⟨27,true,(111387/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [73,195,199,32,64,200],⟨136,false,(475849/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [73,195,199,32,65,67,24],⟨146,false,(132923/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [73,191,40,198,94,0,4],⟨17,true,(6863/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [189,51,47,46,193,202,98],⟨256,true,(34911/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,208,43],⟨235,true,(81411/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,6⟩)) [199,4,29,9,63],⟨129,true,(6429/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 6 9)) [29,7,14,18,4,208,55],⟨259,true,(35963/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 6 9)) [2,40,29,204,4,196,63],⟨127,true,(15939/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [52,209,40,43,199,44,77],⟨267,true,(96157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [40,213,52],⟨269,true,(282157/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [29,205],⟨139,true,(149223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [206,49,27,23,18,197,208],⟨257,true,(118999/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [73,195,214,32,65,67,24],⟨146,false,(332307/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,9,false⟩) [73,195,214,32,66,69],⟨169,false,(96229/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [189,51,47,46,209,216,98],⟨256,true,(27929/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,219,43],⟨235,true,(65129/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,7,9⟩)) [27,14,2,52,218],⟨67,true,(207383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 9)) [0,214,215,111,4,32,61],⟨126,true,(93967/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [52,220,40,43,214,44,77],⟨267,true,(48079/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [40,223,52],⟨269,true,(141079/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,2,true⟩) [218,52,30,27,101,66],⟨127,false,(20259/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,9,false⟩) [218,52,30,27,26,79],⟨579,false,(330123/1000000)⟩⟩]

def recordsRootpppmmppp : Array Endpoint := recordsThrough seedsRootpppmmppp stepsRootpppmmppp 147

theorem recordsRootpppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppp) : RecordsHold A recordsRootpppmmppp := by
  have hsigns := signsRootpppmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmppp_sound S hp) (ancestorsRootpppmmppp_sound S hp) seedsRootpppmmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmppp stepsRootpppmmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmppp stepsRootpppmmppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpppmmppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmppp stepsRootpppmmppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpppmmppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmppp stepsRootpppmmppp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpppmmppp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmppp stepsRootpppmmppp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpppmmppp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmppp stepsRootpppmmppp 144) :=
    S.run_area hsigns h4 (ss := (stepsRootpppmmppp.drop 120).take 24) (by decide +kernel)
  have h6 : RecordsHold A (recordsThrough seedsRootpppmmppp stepsRootpppmmppp 147) :=
    S.run_area hsigns h5 (ss := (stepsRootpppmmppp.drop 144).take 3) (by decide +kernel)
  exact h6

def factorsRootpppmmppp : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.affine 1) [5] 17 6 94 80,[((-94662674929/1000000000000),[]),((769383/1000000),[0,1]),((-769383/1000000),[1]),((471797/1000000),[1,1]),((528203/1000000),[1,3])]⟩,
   ⟨.quadArea (2,7,1,0) true (.original (.scalar 190)) [5] 212 204 94 207,[((-1775397393/62500000000),[]),((-262763/1000000),[0,1]),((711763/1000000),[0,8]),((262763/1000000),[1,9])]⟩,
   ⟨.quadArea (2,9,1,0) true (.original (.scalar 60)) [5] 210 9 94 4,[((-28613589/1000000000),[]),((-2500546621/6250000000),[0,1]),((879439/1000000),[0,12]),((2500546621/6250000000),[1,13])]⟩,
   ⟨.quadArea (2,3,1,5) true (.original (.scalar 71)) [6] 16 220 18 19,[((-3127311/200000000),[]),((741859230087/1000000000000),[0]),((-200523362311/1000000000000),[0,1]),((-4229186467/7812500000),[0,4]),((200523362311/1000000000000),[1,2]),((4229186467/7812500000),[2,4]),((-4229186467/7812500000),[5])]⟩,
   ⟨.quadArea (3,9,1,2) false (.original (.scalar 69)) [6,7] 215 35 16 210,[((-22518369483843/312500000000000),[]),((34189/40000),[0]),((-34189/40000),[0,1]),((3887922193/7812500000),[1,2]),((5579233739/15625000000),[1,13]),((5579233739/15625000000),[2,12]),((-5579233739/15625000000),[13])]⟩,
   ⟨.endpoint (2,3,5) true 71,[((741859230087/1000000000000),[]),((-1),[1,2]),(1,[1,5]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (2,4,5) true 97,[((190257/250000),[]),((-1),[1]),(1,[1,5]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,2,7) true 225,[((20259/40000),[]),(1,[0,1]),((-1),[0,8]),((-1),[1,9])]⟩,
   ⟨.endpoint (1,4,6) false 217,[((332307/500000),[]),((-1),[0,3]),(1,[0,6]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (5,7,9) true 226,[((330123/1000000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,9) true 35,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 32,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 40,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (3,7,9) false 191,[((-197/1600),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) true 43,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,2,5) false 18,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,7) false 23,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,7,9) true 30,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,7) true 106,[((-50603/500000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,5,9) true 26,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,6,7) true 27,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 29,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,7) true 204,[((-111387/500000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,3,9) true 10,[((-347/500),[]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (0,4,5) true 11,[((-93/1000),[]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (0,1,2) false 94,[((-307673/1000000),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,9) true 13,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,6,7) true 221,[((-207383/1000000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,6,8) false 88,[((-4583/31250),[]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,6,9) true 14,[((-347/500),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (5,7,9) true 182,[((-101301/1000000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,7) true 183,[((-109199/1000000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,9) false 52,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,3,4,1) [5,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.relation (.quad (0,6,4,1) [5,7] false) true,[((-93/125),[]),(1,[0,3]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.quadSupport (7,1,0,6) false (.original (.scalar 203)) [5] (.opposite [] [5] (149/20)),[((90891/500000),[0,6]),((-90891/500000),[0,8]),((127767/250000),[6,9]),((-127767/250000),[7,8])]⟩,
   ⟨.quadSupport (0,2,6,9) false (.original (.scalar 59)) [5,7] (.opposite [5,7] [7] (199/10)),[((-604800640573/500000000000),[1,13]),((18507/10000),[6,13]),((-18507/10000),[7,12])]⟩,
   ⟨.quadSupport (6,9,1,2) false (.original (.scalar 218)) [7] (.standard 0),[((-2697/5000),[0,1]),((2697/5000),[0,6]),((96229/200000),[1,7]),((11651/200000),[1,13]),((-11651/200000),[6,13]),((11651/200000),[7,12])]⟩,
   ⟨.quadSupport (5,2,6,9) false (.original (.scalar 75)) [7] (.opposite [7] [7] 12),[((28327149029/50000000000),[1,5]),((-28327149029/50000000000),[1,13]),((279/250),[4,7]),((-27472850971/50000000000),[4,13]),((-279/250),[5,6]),((27472850971/50000000000),[5,12]),((279/250),[6,13]),((-279/250),[7,12])]⟩]

def polynomialsRootpppmmppp : List Polynomial := factorsRootpppmmppp.map PhysicalFactor.polynomial

theorem factorsRootpppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppp) : ∀ p ∈ polynomialsRootpppmmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmppp_sound S hp) (signsRootpppmmppp_sound S hp) (recordsRootpppmmppp_sound S hp)
  decide +kernel

def midRootpppmmppp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((118409/1000000),(217331/500000)),((24039/100000),(599997/1000000)),((717371/1000000),(171459/200000)),((221087/1000000),(364493/500000)),((42837/200000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(262357/500000)),((10571/100000),(284719/1000000)),((52299/62500),1)]

def boxRootpppmmppp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((118409/1000000),(217331/500000)),((24039/100000),(599997/1000000)),((358761/500000),(171459/200000)),((222533/1000000),(690071/1000000)),((7543/31250),(31977/50000)),((192683/500000),(172393/200000)),((356243/500000),1),((105749/1000000),(11131/25000)),((10571/100000),(284719/1000000)),((5231/6250),1)]

def cutsRootpppmmppp : List Cut := [
   ⟨31,9,true,(297139/1000000)⟩,
   ⟨22,9,true,(384047/1000000)⟩,
   ⟨32,7,true,(222517/1000000)⟩,
   ⟨34,8,true,(120683/500000)⟩,
   ⟨15,9,false,(172393/200000)⟩,
   ⟨43,7,false,(690071/1000000)⟩,
   ⟨44,11,false,(11131/25000)⟩,
   ⟨22,9,true,(192661/500000)⟩,
   ⟨33,6,true,(358761/500000)⟩,
   ⟨33,13,true,(5231/6250)⟩,
   ⟨32,7,true,(222533/1000000)⟩,
   ⟨34,8,true,(7543/31250)⟩,
   ⟨22,9,true,(192683/500000)⟩]

theorem midRootpppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppp) : midRootpppmmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppp) : boxRootpppmmppp.Holds x := by
  have hb := midRootpppmmppp_sound S hp
  have hf := factorsRootpppmmppp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((118409/1000000),(217331/500000)),((24039/100000),(599997/1000000)),((358761/500000),(171459/200000)),((222533/1000000),(690071/1000000)),((7543/31250),(31977/50000)),((192683/500000),(172393/200000)),((356243/500000),1),((105749/1000000),(11131/25000)),((10571/100000),(284719/1000000)),((5231/6250),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmppp.drop 0).take 13) (by decide +kernel)
  exact b0

def combinationRootpppmmppp : Combination := ⟨[.coordinate 6 true,.coordinate 13 false,.physical 38,.coordinate 0 true,.coordinate 5 true,.coordinate 8 false,.coordinate 8 true,.coordinate 7 false,.coordinate 12 true,.coordinate 9 false,.coordinate 3 false,.physical 37,.coordinate 12 false,.physical 39,.coordinate 1 true,.coordinate 1 false,.coordinate 4 false,.coordinate 5 false,.coordinate 2 true,.coordinate 3 true,.coordinate 4 true,.coordinate 0 false,.coordinate 2 false,.coordinate 9 true,.coordinate 13 true,.coordinate 7 true,.coordinate 6 false,.physical 27,.physical 25,.physical 28,.physical 12,.physical 21,.physical 29,.physical 17,.physical 23,.physical 8,.physical 13,.physical 24,.physical 19,.physical 7,.physical 18,.physical 14,.physical 16,.physical 36,.physical 26,.physical 35,.physical 22,.physical 30,.physical 33,.physical 5,.physical 6,.physical 20,.physical 34,.physical 9,.physical 0,.physical 1,.physical 2,.physical 40,.physical 41,.physical 45,.physical 42,.physical 46,.physical 3,.physical 4,.physical 47,.physical 48,.physical 10,.physical 11],
   [(232,[0,1]),
    (2,[1,2]),
    (1,[2,2]),
    (15,[3,4,5]),
    (92,[3,6,7]),
    (36,[3,8,9]),
    (6,[1,3,10]),
    (2,[3,7,11]),
    (58,[2,3,5]),
    (5,[3,12,13]),
    (36,[6,7,14]),
    (201,[6,13,14]),
    (21,[8,9,14]),
    (35,[13,14,15]),
    (46,[10,13,14]),
    (174,[13,14,16]),
    (27,[13,14,17]),
    (412,[2,8,18]),
    (6,[2,15,18]),
    (5,[1,6,19]),
    (5,[1,15,19]),
    (33,[4,20,21]),
    (641,[0,20,22]),
    (63,[0,9,20]),
    (363,[0,1,20]),
    (4,[13,20,23]),
    (119,[8,20,22]),
    (48,[13,20,21]),
    (143,[7,9,20]),
    (98,[5,13,20]),
    (42,[2,9,20]),
    (29,[4,4,11]),
    (58,[0,4,15]),
    (981,[0,4,10]),
    (9,[0,2,4]),
    (94,[4,8,21]),
    (118,[4,8,22]),
    (83,[4,5,8]),
    (65,[4,11,24]),
    (230,[4,11,21]),
    (5,[4,11,15]),
    (21,[4,5,11]),
    (156,[0,1,6]),
    (141,[0,11,23]),
    (57,[0,2,23]),
    (4,[0,8,21]),
    (262,[0,11,24]),
    (392,[0,1,21]),
    (119,[0,11,21]),
    (148,[0,11,22]),
    (274,[0,1,10]),
    (142,[0,5,13]),
    (257,[0,1,9]),
    (821,[0,12,13]),
    (257,[8,9,25]),
    (9,[8,11,25]),
    (6,[11,24,25]),
    (91,[11,21,25]),
    (14,[6,8,21]),
    (3,[1,6,15]),
    (21,[1,6,16]),
    (9,[6,13,26]),
    (37,[1,1,6]),
    (173,[1,8,23]),
    (98,[1,15,23]),
    (253,[12,13,23]),
    (76,[1,8,22]),
    (288,[2,7,8]),
    (5,[8,9,11]),
    (136,[1,5,24]),
    (20,[12,13,24]),
    (24,[17,21,26]),
    (32,[9,21,26]),
    (53,[13,21,26]),
    (1,[5,11,21]),
    (20,[9,11,21]),
    (36,[1,15,16]),
    (134,[1,15,17]),
    (2,[2,15,17]),
    (25,[5,13,15]),
    (1,[9,11,15]),
    (5,[9,22,26]),
    (9,[2,10,17]),
    (148,[10,13,26]),
    (2,[10,12,13]),
    (16,[1,10,13]),
    (260,[13,16,26]),
    (154,[9,13,16]),
    (342,[12,13,16]),
    (185,[9,17,26]),
    (94,[7,9,11]),
    (3,[7,11,12]),
    (23,[5,12,13]),
    (159,[13,27]),
    (2,[11,28]),
    (94,[4,29]),
    (556,[0,29]),
    (530,[25,29]),
    (72,[5,29]),
    (24,[1,29]),
    (594,[3,30]),
    (361,[0,30]),
    (253,[23,30]),
    (295,[17,30]),
    (23,[5,30]),
    (178,[18,31]),
    (426,[0,31]),
    (159,[25,31]),
    (49,[24,31]),
    (83,[5,31]),
    (62,[4,32]),
    (1000,[0,32]),
    (167,[21,32]),
    (12,[15,32]),
    (180,[22,32]),
    (4,[10,32]),
    (342,[12,32]),
    (29,[4,33]),
    (834,[0,33]),
    (226,[21,33]),
    (7,[15,33]),
    (269,[22,33]),
    (4,[10,33]),
    (15,[5,33]),
    (47,[9,33]),
    (5,[3,34]),
    (412,[14,34]),
    (708,[6,34]),
    (128,[1,35]),
    (408,[36]),
    (248,[6,36]),
    (94,[21,36]),
    (901,[16,36]),
    (164,[9,36]),
    (89,[13,37]),
    (718,[26,38]),
    (1,[11,39]),
    (5,[14,40]),
    (141,[26,40]),
    (94,[7,40]),
    (255,[41]),
    (5,[19,41]),
    (201,[0,41]),
    (184,[24,41]),
    (42,[21,41]),
    (36,[16,41]),
    (47,[17,41]),
    (257,[7,41]),
    (98,[6,42]),
    (41,[21,42]),
    (727,[15,42]),
    (158,[9,42]),
    (460,[12,42]),
    (887,[43]),
    (247,[3,43]),
    (26,[14,43]),
    (485,[24,43]),
    (98,[16,43]),
    (175,[17,43]),
    (29,[4,44]),
    (981,[0,44]),
    (1,[24,44]),
    (239,[21,44]),
    (21,[5,44]),
    (174,[2,45]),
    (485,[46]),
    (333,[24,46]),
    (36,[15,46]),
    (148,[17,46]),
    (562,[12,46]),
    (48,[2,46]),
    (56,[47]),
    (127,[9,47]),
    (15,[4,48]),
    (10,[11,48]),
    (150,[2,48]),
    (129,[1,49]),
    (65,[1,50]),
    (169,[15,51]),
    (26,[7,51]),
    (10,[2,51]),
    (35,[26,52]),
    (127,[1,53]),
    (88,[13,54]),
    (115,[1,55]),
    (6,[1,56]),
    (16,[1,57]),
    (134,[1,58]),
    (205,[1,59]),
    (2,[11,60]),
    (193,[1,61]),
    (91,[1,62]),
    (269,[1,63]),
    (547,[1,64]),
    (143,[1,65]),
    (22,[66]),
    (514,[26,66]),
    (414,[12,66]),
    (24,[1,66]),
    (127,[0,67]),
    (20,[9,67])]⟩

theorem terminalRootpppmmppp_checked : combinationRootpppmmppp.check polynomialsRootpppmmppp boxRootpppmmppp = true := by decide +kernel

theorem caseRootpppmmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmppp) : False :=
  Combination.false_of_check (boxRootpppmmppp_sound S hp) (factorsRootpppmmppp_sound S hp) terminalRootpppmmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
