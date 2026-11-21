module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmpp

/-! Exact signed and affine deductions for rootpppmmppm. -/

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

def pathRootpppmmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) true,Bracket.fact (5,6,7) true,Bracket.fact (1,6,7) false]

def inputRootpppmmppm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((118409/1000000),(217331/500000)),((24039/100000),(599997/1000000)),((717371/1000000),(171459/200000)),((221087/1000000),(364493/500000)),((42837/200000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(262357/500000)),((10571/100000),(284719/1000000)),((52299/62500),1)]

theorem inputRootpppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppm) : inputRootpppmmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppm) (by decide +kernel) hp))) (boxRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppm) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmppm : List SignStep := [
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
   .extreme 2 8 true ⟨(5,6,9),[],8,Bracket.fact (5,6,8) false⟩,
   .extreme 8 3 true ⟨(5,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,5,6),[7],3,Bracket.fact (6,1,3) false⟩ true (33142231599/62500000000) .box,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,3,7) false),
   .plucker ⟨3,1,2,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨5,1,6,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,3,5,7⟩ (Bracket.fact (6,3,7) true),
   .capacity ⟨(3,5,8),[6],7,Bracket.fact (3,5,7) false⟩ true (68236024991/100000000000) .box,
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,0,7) false)]

def tableRootpppmmppm : List SFact := conclusions (initial ++ pathRootpppmmppm) traceRootpppmmppm

theorem signsRootpppmmppm_checked :
    replaySigns inputRootpppmmppm (initial ++ pathRootpppmmppm) traceRootpppmmppm = some tableRootpppmmppm := by decide +kernel

theorem signsRootpppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppm) : AllHold (SFact.Holds V) tableRootpppmmppm :=
  S.stage_signs hp (inputRootpppmmppm_sound S hp) signsRootpppmmppm_checked

def seedsRootpppmmppm : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(20194595177/100000000000)),
   (.floor (0,2,5) true,(1109904669/10000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(2414697129/6250000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,9) true [5,7],(347/500)),
   (.cost (0,4,5) true [],(93/1000)),
   (.cost (0,4,6) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,9) true [5,7],(347/500)),
   (.floor (0,8,9) true,(223400419829/500000000000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(46871/500000)⟩ 0,(46871/500000)),
   (.floor (1,3,4) true,(12024046171/100000000000)),
   (.cost (1,3,5) false [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 1,(60101/500000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 2,(121673/1000000)),
   (.floor (1,4,6) false,(7793527629/50000000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(295499/1000000)⟩ 3,(295499/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 4,(60101/500000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 5,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 6,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.ancestor ⟨359,true,(305719/1000000)⟩ 7,(305719/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨459,true,(119389/1000000)⟩ 8,(119389/1000000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 9,(12089/15625)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95376382023/100000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,3) true .box,(87975953829/100000000000)),
   (.cap (1,2,6) true .box,(34229999283/50000000000)),
   (.cap (1,3,5) false .box,(639369881591/1000000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,5,6) true .box,(33142231599/62500000000)),
   (.cap (2,3,5) true .box,(741859230087/1000000000000)),
   (.cap (2,3,9) true .box,(212871051/250000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨269,false,(635019/1000000)⟩ 10,(635019/1000000)),
   (.cap (3,4,5) true .box,(602036072413/1000000000000)),
   (.cap (3,5,9) false .box,(677784686441/1000000000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.ancestor ⟨459,false,(58773/100000)⟩ 11,(58773/100000))]

def ancestorsRootpppmmppm : Array Endpoint := #[
   ⟨127,true,(46871/500000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨145,true,(121673/1000000)⟩,
   ⟨235,true,(295499/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨359,true,(305719/1000000)⟩,
   ⟨459,true,(119389/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨269,false,(635019/1000000)⟩,
   ⟨459,false,(58773/100000)⟩]

theorem seedsRootpppmmppm_checked :
    (seedsRootpppmmppm.all (fun (b,v) => b.check inputRootpppmmppm tableRootpppmmppm ancestorsRootpppmmppm v)) = true := by decide +kernel

private theorem ancestorRootpppmmppmValue0 :
    recordAt recordsRootpppmmpp 82 = (⟨127,true,(46871/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue1 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue2 :
    recordAt recordsGlobalFinal 133 = (⟨145,true,(121673/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue3 :
    recordAt recordsRootpppmmpp 113 = (⟨235,true,(295499/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue4 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue5 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue6 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue7 :
    recordAt recordsRootpppmmpp 101 = (⟨359,true,(305719/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue8 :
    recordAt recordsGlobalFinal 139 = (⟨459,true,(119389/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue9 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue10 :
    recordAt recordsRootpppmmpp 106 = (⟨269,false,(635019/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmppmValue11 :
    recordAt recordsRootpppmmpp 42 = (⟨459,false,(58773/100000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppm) : RecordsHold A ancestorsRootpppmmppm := by
  intro i hi
  have h : i < 12 := hi
  interval_cases i
  · change (⟨127,true,(46871/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue0 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppm) (by decide +kernel) hp)) 82)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppm) (by decide +kernel) hp)) 137)
  · change (⟨145,true,(121673/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppm) (by decide +kernel) hp)) 133)
  · change (⟨235,true,(295499/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue3 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppm) (by decide +kernel) hp)) 113)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppm) (by decide +kernel) hp)) 136)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppm) (by decide +kernel) hp)) 132)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppm) (by decide +kernel) hp)) 127)
  · change (⟨359,true,(305719/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue7 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppm) (by decide +kernel) hp)) 101)
  · change (⟨459,true,(119389/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppm) (by decide +kernel) hp)) 139)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmppm) (by decide +kernel) hp)) 120)
  · change (⟨269,false,(635019/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue10 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppm) (by decide +kernel) hp)) 106)
  · change (⟨459,false,(58773/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmppmValue11 ▸ (S.area_record (recordsRootpppmmpp_sound S (scope_sound (earlier := pathRootpppmmpp) (later := pathRootpppmmppm) (by decide +kernel) hp)) 42)

def stepsRootpppmmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,4) 5)) [23,10,1],⟨14,true,(307673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [50,10,12],⟨49,true,(305389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [38,18,28],⟨126,true,(139871/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,6⟩)) [10,2,11,1,56],⟨56,true,(94599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,9⟩)) [22,2,21,3,55],⟨169,true,(26163/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,5,6⟩)) [24,1,26,75,57],⟨145,true,(66517/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [15,27,17,22,64],⟨129,true,(11843/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,7,9⟩)) [33,7,41,4,68],⟨27,true,(148649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [33,81,41,15,68],⟨127,true,(28651/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [31,40,32,37,68],⟨256,true,(11031/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [32,20,45,15,67],⟨136,true,(4879/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [35,45,32,47,67],⟨369,true,(5013/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,5,7⟩)) [28,78,2,51,66],⟨67,true,(2161/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,7,9⟩)) [28,13,79,87,57],⟨679,true,(20953/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,3,4,6⟩)) [44,13,86,76,60],⟨469,true,(107799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 4 9)) [30,12,44,5,35,10,69],⟨35,true,(6953/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [82,79,41,2,7,28,63],⟨79,true,(42371/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 9)) [10,79,12,24,76,26,57],⟨459,true,(72547/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 2 3 7 9)) [33,79,41,85,35,28,63],⟨379,true,(19187/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 6 8 9)) [53,4,14,32,13,34,68],⟨68,true,(4583/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 6 7)) [2,41,28,7,87,81,70],⟨17,true,(184013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [85,41,48,81,28,35,70],⟨137,true,(27369/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,95,45,64],⟨67,true,(143893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [77,46,28,31,83,45,64],⟨267,true,(100341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [15,53,22,39,81,49,68],⟨168,true,(101863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [80,10,1],⟨14,true,(159517/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,9))) [92,10,12],⟨49,true,(165547/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [32,62,85],⟨126,false,(132957/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [98,83,28],⟨126,true,(61589/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [32,84,45],⟨235,true,(29631/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,98,48],⟨237,true,(286341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [68,41,93],⟨237,false,(604989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,98,88],⟨269,true,(149053/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [93,46,52],⟨359,true,(42437/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,9))) [52,51,88],⟨569,true,(58153/200000)⟩⟩,
   ⟨.support (.quad (6,0,1,9) [5,7] false (.standard 2)) [13,57],⟨169,true,(13809/125000)⟩⟩,
   ⟨.support (.pentagon (5,6,3,4,9) true) [109,74],⟨456,true,(24743/200000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [100],⟨12,true,(159517/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [15],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,17,5,1,91,29,41],⟨579,true,(102193/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,true⟩) [57,26,78,1,100,24],⟨145,true,(137237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,26,78,1,101,25,89],⟨459,true,(1829/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,97,95,13,110],⟨679,true,(106651/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,2,3,true⟩) [60,108,12,90,58,68],⟨235,false,(23149/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,9),5,1,4,false⟩) [61,116,12,10,56,25],⟨145,false,(288263/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,9),5,2,8,false⟩) [61,116,12,10,6,36,42],⟨258,true,(102727/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [62,32,85,103,3,59,60],⟨69,false,(166561/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [102,98,28,83,22,35,86],⟨379,true,(50339/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [65,49,99,85,17,104,120],⟨256,true,(121289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [118,45,123,32,62,17],⟨126,false,(129437/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [118,45,123,32,16,19,115],⟨146,true,(41311/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [106,48,98,32,35,122],⟨369,true,(27527/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,126,107,32,68],⟨269,false,(12417/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,122,41,105,15,81],⟨127,true,(37/320)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,122,41,105,68],⟨237,false,(557129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [127,117,41,98,112,2,3],⟨17,true,(44371/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [127,117,41,98,17,26,27],⟨157,true,(120861/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,2,false⟩) [72,114,122,46,4,5,7],⟨27,true,(162487/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,3,false⟩) [72,114,122,46,90,9],⟨37,true,(64137/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [73,53,126,49,104,120,37],⟨256,true,(65077/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [116,10,12],⟨49,true,(3689/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [98,128,28],⟨126,true,(154483/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [131,28,51],⟨156,true,(306861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,134,45],⟨235,true,(158077/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [122,46,114],⟨359,true,(396549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,96,48,15,129],⟨136,true,(13869/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [35,48,32,122,129],⟨369,true,(149459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,135,44,7,60],⟨249,true,(3061/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,3,4,6⟩)) [44,13,141,135,60],⟨469,true,(125479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 4 5 6)) [111,3,137,135,125,12,121],⟨145,true,(33639/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [132,110,41,2,7,28,124],⟨79,true,(182981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 9)) [10,110,12,125,135,137,57],⟨459,true,(184089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,41,22,132,3,105,60],⟨127,true,(116069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [140,41,48,81,28,35,127],⟨137,true,(17809/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,130,45,64],⟨67,true,(149397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [136,46,28,138,147,45,64],⟨267,true,(10781/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [144,10,1],⟨14,true,(70839/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,9))) [146,10,12],⟨49,true,(370089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [150,147,28],⟨126,true,(316879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,150,48],⟨237,true,(29381/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,150,117],⟨269,true,(307461/1000000)⟩⟩,
   ⟨.support (.pentagon (5,6,3,4,1) true) [137,119],⟨456,true,(5357/40000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [151],⟨12,true,(70839/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,17,5,1,145,29,41],⟨579,true,(20763/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,4,9,false⟩) [55,148,133,130,152,25,44],⟨479,true,(8617/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,137,78,1,152,25,143],⟨459,true,(209741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,149,130,13,110],⟨679,true,(107457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,2,3,true⟩) [60,139,12,90,58,68],⟨235,false,(147223/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [62,32,140,153,3,59,60],⟨69,false,(831393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [124,150,28,147,22,35,141],⟨379,true,(207903/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [162,45,134,32,16,19,144],⟨146,true,(169439/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [129,48,150,32,35,164],⟨369,true,(18819/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [129,48,150,32,142,44,159],⟨469,true,(68031/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,166,155,32,68],⟨269,false,(607933/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,164,41,154,15,81],⟨127,true,(14583/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,164,41,154,68],⟨237,false,(275291/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [168,161,41,150,157,2,3],⟨17,true,(231107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [168,161,41,150,17,137,27],⟨157,true,(25143/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [73,53,166,49,138,120,37],⟨256,true,(132693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [160,10,12],⟨49,true,(395741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [150,169,28],⟨126,true,(158737/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [172,28,51],⟨156,true,(62343/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,173,45],⟨235,true,(318693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [164,46,158],⟨359,true,(202359/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,157,55],⟨129,true,(121757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [154,179,41,15,68],⟨127,true,(29453/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,148,48,15,170],⟨136,true,(14129/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [35,48,32,164,170],⟨369,true,(76171/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,174,44,7,60],⟨249,true,(32563/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 4 5 6)) [156,3,176,174,165,12,163],⟨145,true,(182309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [181,41,48,179,28,35,168],⟨137,true,(73203/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,171,45,64],⟨67,true,(150743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [175,46,28,177,180,45,64],⟨267,true,(10967/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [184,10,1],⟨14,true,(368309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [32,62,181],⟨126,false,(64547/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [187,180,28],⟨126,true,(160241/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,187,48],⟨237,true,(29567/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,187,161],⟨269,true,(310127/1000000)⟩⟩,
   ⟨.support (.pentagon (5,6,3,4,1) true) [176,119],⟨456,true,(136043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [188],⟨12,true,(368309/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,176,78,1,174,25,167],⟨459,true,(27929/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,186,171,174,25,167],⟨479,true,(5741/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,186,171,13,110],⟨679,true,(53827/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,2,3,true⟩) [60,178,12,90,58,68],⟨235,false,(735449/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [62,32,181,190,3,59,60],⟨69,false,(415587/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [189,187,28,180,22,35,182],⟨379,true,(208741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [198,45,173,32,16,19,184],⟨146,true,(171269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [170,48,187,32,35,200],⟨369,true,(152483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [170,48,187,32,183,44,196],⟨469,true,(35207/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,202,192,32,68],⟨269,false,(303001/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,200,41,191,15,179],⟨127,true,(59039/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,200,41,191,68],⟨237,false,(34359/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [204,197,41,187,194,2,3],⟨17,true,(234139/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [204,197,41,187,17,176,27],⟨157,true,(25313/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [73,53,202,49,177,120,37],⟨256,true,(66509/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [195,10,12],⟨49,true,(51179/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [187,205,28],⟨126,true,(80187/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [208,28,51],⟨156,true,(62513/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,209,45],⟨235,true,(159509/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,194,55],⟨129,true,(24737/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [191,214,41,15,68],⟨127,true,(118747/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,185,48,15,206],⟨136,true,(142171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [35,48,32,200,206],⟨369,true,(38179/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,210,44,7,60],⟨249,true,(335593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 4 5 6)) [193,3,212,210,201,12,199],⟨145,true,(188353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [216,41,48,214,28,35,204],⟨137,true,(18413/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,207,45,64],⟨67,true,(9449/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [211,46,28,213,215,45,64],⟨267,true,(11033/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [219,10,1],⟨14,true,(374353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [32,62,216],⟨126,false,(644589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,222,48],⟨237,true,(29633/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,222,197],⟨269,true,(38873/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [223],⟨12,true,(374353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,212,78,1,210,25,203],⟨459,true,(115017/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,221,207,210,25,203],⟨479,true,(73433/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,221,207,13,110],⟨679,true,(107719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [224,222,28,215,22,35,217],⟨379,true,(104489/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [206,48,222,32,35,231],⟨369,true,(38189/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [206,48,222,32,218,44,229],⟨469,true,(143151/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,232,226,32,68],⟨269,false,(605729/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,231,41,225,15,214],⟨127,true,(118843/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,231,41,225,68],⟨237,false,(549507/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [234,230,41,222,227,2,3],⟨17,true,(235307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [234,230,41,222,17,212,27],⟨157,true,(12671/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [73,53,232,49,213,120,37],⟨256,true,(133059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [228,10,12],⟨49,true,(208017/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [222,235,28],⟨126,true,(322173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [46,220,238],⟨135,true,(183507/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [238,28,51],⟨156,true,(31271/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,239,45],⟨235,true,(319059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,227,55],⟨129,true,(124511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [225,245,41,15,68],⟨127,true,(119131/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,220,48,15,236],⟨136,true,(8899/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [35,48,32,231,236],⟨369,true,(76411/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,240,44,7,60],⟨249,true,(85099/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,240,242,60],⟨145,true,(191227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [247,41,48,245,28,35,234],⟨137,true,(14753/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,237,45,64],⟨67,true,(75677/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [241,46,28,244,246,45,64],⟨267,true,(110599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [250,10,1],⟨14,true,(377227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [32,62,247],⟨126,false,(80547/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,253,48],⟨237,true,(296599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,253,230],⟨269,true,(155659/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [254],⟨12,true,(377227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,243,78,1,240,25,233],⟨459,true,(233119/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,252,237,240,25,233],⟨479,true,(148479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,252,237,13,110],⟨679,true,(3367/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [255,253,28,246,22,35,248],⟨379,true,(104523/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [236,48,253,32,35,262],⟨369,true,(152833/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [236,48,253,32,249,44,260],⟨469,true,(144259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,263,257,32,68],⟨269,false,(151413/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,262,41,256,15,245],⟨127,true,(11917/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,262,41,256,68],⟨237,false,(549439/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [265,261,41,253,258,2,3],⟨17,true,(29481/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [265,261,41,253,17,243,27],⟨157,true,(126737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [73,53,263,49,244,120,37],⟨256,true,(26613/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [259,10,12],⟨49,true,(419119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [253,266,28],⟨126,true,(322769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [46,251,269],⟨135,true,(367267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [269,28,51],⟨156,true,(312737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,270,45],⟨235,true,(63813/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,258,55],⟨129,true,(124903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [256,276,41,15,68],⟨127,true,(119307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,251,48,15,267],⟨136,true,(3561/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [35,48,32,262,267],⟨369,true,(38213/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,271,44,7,60],⟨249,true,(342641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,271,273,60],⟨145,true,(7701/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [278,41,48,276,28,35,265],⟨137,true,(147617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,268,45,64],⟨67,true,(151433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [272,46,28,275,277,45,64],⟨267,true,(13839/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [281,10,1],⟨14,true,(15141/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [32,62,278],⟨126,false,(4027/6250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,284,48],⟨237,true,(37089/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,284,261],⟨269,true,(9733/31250)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [285],⟨12,true,(15141/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,274,78,1,271,25,264],⟨459,true,(117273/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,283,268,271,25,264],⟨479,true,(149241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,283,268,13,110],⟨679,true,(26939/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [286,284,28,277,22,35,279],⟨379,true,(52267/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [267,48,284,32,35,293],⟨369,true,(19107/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [267,48,284,32,280,44,291],⟨469,true,(72387/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,294,288,32,68],⟨269,false,(605629/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,293,41,287,15,276],⟨127,true,(119323/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,293,41,287,68],⟨237,false,(549417/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [296,292,41,284,289,2,3],⟨17,true,(23609/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [296,292,41,284,17,274,27],⟨157,true,(63371/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [73,53,294,49,275,120,37],⟨256,true,(66533/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [290,10,12],⟨49,true,(210273/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [284,297,28],⟨126,true,(64607/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [46,282,300],⟨135,true,(367359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [300,28,51],⟨156,true,(156371/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,301,45],⟨235,true,(159533/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,289,55],⟨129,true,(125081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [287,307,41,15,68],⟨127,true,(23877/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,282,48,15,298],⟨136,true,(7123/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [35,48,32,293,298],⟨369,true,(76431/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,302,44,7,60],⟨249,true,(1074/3125)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,302,304,60],⟨145,true,(38623/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [309,41,48,307,28,35,296],⟨137,true,(147653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,299,45,64],⟨67,true,(37867/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [303,46,28,306,308,45,64],⟨267,true,(55381/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [312,10,1],⟨14,true,(75823/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [32,62,309],⟨126,false,(6443/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,315,48],⟨237,true,(148381/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,315,292],⟨269,true,(155759/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [316],⟨12,true,(75823/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,305,78,1,302,25,295],⟨459,true,(58801/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,314,299,302,25,295],⟨479,true,(29919/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,314,299,13,110],⟨679,true,(107761/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [317,315,28,308,22,35,310],⟨379,true,(209077/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [298,48,315,32,35,324],⟨369,true,(4777/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [298,48,315,32,311,44,322],⟨469,true,(36253/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,325,319,32,68],⟨269,false,(605621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,324,41,318,15,307],⟨127,true,(119393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,324,41,318,68],⟨237,false,(17169/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [327,323,41,315,320,2,3],⟨17,true,(1181/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [327,323,41,315,17,305,27],⟨157,true,(126743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [321,10,12],⟨49,true,(105301/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [315,328,28],⟨126,true,(64631/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [46,313,331],⟨135,true,(91849/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [331,28,51],⟨156,true,(312743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,320,55],⟨129,true,(125161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [318,336,41,15,68],⟨127,true,(5971/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,313,48,15,329],⟨136,true,(142469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [35,48,32,324,329],⟨369,true,(76433/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,332,44,7,60],⟨249,true,(172079/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,332,334,60],⟨145,true,(38677/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [338,41,48,336,28,35,327],⟨137,true,(147669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,330,45,64],⟨67,true,(37871/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [333,46,28,306,337,45,64],⟨267,true,(22157/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [320,324,4,29,0,41,62],⟨79,true,(23101/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [341,10,1],⟨14,true,(75877/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [32,62,338],⟨126,false,(644291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,344,48],⟨237,true,(59357/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,344,323],⟨269,true,(155773/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [346],⟨12,true,(75877/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,17,5,1,345,29,41],⟨579,true,(20807/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,335,78,1,332,25,326],⟨459,true,(117753/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,343,330,332,25,326],⟨479,true,(74879/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,343,330,13,110],⟨679,true,(107763/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [347,344,28,337,22,35,339],⟨379,true,(209081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [329,48,344,32,35,355],⟨369,true,(152867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [329,48,344,32,340,44,353],⟨469,true,(145121/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,356,349,32,68],⟨269,false,(302809/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,355,41,348,15,336],⟨127,true,(1866/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,355,41,348,68],⟨237,false,(137351/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [358,354,41,344,350,2,3],⟨17,true,(236249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [358,354,41,344,17,335,27],⟨157,true,(15843/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,3,false⟩) [72,351,355,46,90,9],⟨37,true,(64771/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [352,10,12],⟨49,true,(210753/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [344,359,28],⟨126,true,(323209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [46,342,362],⟨135,true,(367413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [362,28,51],⟨156,true,(39093/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,350,55],⟨129,true,(62599/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [348,368,41,15,68],⟨127,true,(119437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,342,48,15,360],⟨136,true,(17809/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [35,48,32,355,360],⟨369,true,(38217/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,364,44,7,60],⟨249,true,(172189/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,364,366,60],⟨145,true,(193509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [370,41,48,368,28,35,358],⟨137,true,(36919/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,361,45,64],⟨67,true,(151491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [365,46,28,306,369,45,64],⟨267,true,(22159/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [350,355,4,29,0,41,62],⟨79,true,(92437/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [373,10,1],⟨14,true,(379509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [32,62,370],⟨126,false,(10067/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [46,374,362],⟨135,true,(18371/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,376,48],⟨237,true,(59359/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [68,32,371],⟨269,false,(605617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [378],⟨12,true,(379509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,17,5,1,377,29,41],⟨579,true,(104043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,367,78,1,364,25,357],⟨459,true,(47129/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,375,361,364,25,357],⟨479,true,(149833/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,375,361,13,110],⟨679,true,(26941/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [379,376,28,369,22,35,371],⟨379,true,(104541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,3,true⟩) [360,48,376,32,15,374],⟨136,true,(71237/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [360,48,376,32,372,44,386],⟨469,true,(36293/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,388,41,381,15,368],⟨127,true,(59719/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,388,41,381,68],⟨237,false,(549403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [382,387,41,376,383,2,3],⟨17,true,(14767/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [385,10,12],⟨49,true,(84329/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [62,32,389],⟨126,false,(322143/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [376,391,28],⟨126,true,(323233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [388,46,384],⟨359,true,(3249/8000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,383,55],⟨129,true,(25043/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [381,398,41,15,68],⟨127,true,(29861/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,394,44,7,60],⟨249,true,(344479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,394,380,60],⟨145,true,(38713/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [389,41,48,398,28,35,382],⟨137,true,(147679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,393,45,64],⟨67,true,(30299/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [396,46,28,306,399,45,64],⟨267,true,(110799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [401,10,1],⟨14,true,(75913/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [46,402,362],⟨135,true,(367423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,404,48],⟨237,true,(296799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,404,387],⟨269,true,(311563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [405],⟨12,true,(75913/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,367,78,1,394,25,390],⟨459,true,(235709/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [57,28,403,393,8,19,43],⟨347,true,(114909/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,403,393,394,25,390],⟨479,true,(37467/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [57,28,403,393,13,110],⟨679,true,(21553/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,2,3,true⟩) [60,397,12,90,58,68],⟨235,false,(367667/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [395,404,28,399,22,35,371],⟨379,true,(209083/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,9,false⟩) [392,48,404,32,35,415],⟨369,true,(152869/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [392,48,404,32,400,44,412],⟨469,true,(29039/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,9,false⟩) [68,416,408,32,68],⟨269,false,(37851/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,415,41,407,15,398],⟨127,true,(23889/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [68,415,41,407,68],⟨237,false,(274701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [418,413,41,404,409,2,3],⟨17,true,(236283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [410,10,12],⟨49,true,(421709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [404,419,28],⟨126,true,(80811/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,409,55],⟨129,true,(125223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [407,424,41,15,68],⟨127,true,(119447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [32,402,48,15,420],⟨136,true,(5699/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,422,44,7,60],⟨249,true,(172263/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,422,406,60],⟨145,true,(193591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [426,41,48,424,28,35,418],⟨137,true,(923/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,421,45,64],⟨67,true,(18937/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [423,46,28,306,425,45,64],⟨267,true,(110801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [409,415,4,29,0,41,62],⟨79,true,(92459/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [428,10,1],⟨14,true,(379591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [46,429,362],⟨135,true,(5741/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,431,48],⟨237,true,(296801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [433],⟨12,true,(379591/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,17,5,1,432,29,41],⟨579,true,(6503/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,367,78,1,422,25,417],⟨459,true,(235739/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,430,421,422,25,417],⟨479,true,(37471/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [414,45,301,32,16,19,428],⟨146,true,(5397/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [420,48,431,32,427,44,439],⟨469,true,(72603/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,2,false⟩) [68,415,41,435,15,424],⟨127,true,(14931/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [418,413,41,431,436,2,3],⟨17,true,(236287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [438,10,12],⟨49,true,(421739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [431,442,28],⟨126,true,(323249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [415,46,437],⟨359,true,(406131/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,436,55],⟨129,true,(62613/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [435,447,41,15,68],⟨127,true,(119449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,444,44,7,60],⟨249,true,(86137/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,444,434,60],⟨145,true,(193603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [426,41,48,447,28,35,418],⟨137,true,(147681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 7)) [2,46,28,90,443,45,64],⟨67,true,(151497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [445,46,28,306,448,45,64],⟨267,true,(55401/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [450,10,1],⟨14,true,(379603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,6))) [440,56,2],⟨46,true,(5813/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [28,57,452],⟨17,false,(509717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [453,448,28],⟨126,true,(323251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [46,451,362],⟨135,true,(14697/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [32,453,48],⟨237,true,(148401/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [454],⟨12,true,(379603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,6,false⟩) [56,450,10,1,2,455],⟨56,true,(473/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,1,false⟩) [57,367,461,1,57],⟨15,false,(34687/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,367,461,1,444,25,441],⟨459,true,(235753/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,452,443,444,25,441],⟨479,true,(149891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,2,3,true⟩) [60,446,12,90,58,68],⟨235,false,(735333/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [420,48,453,32,449,44,464],⟨469,true,(14521/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [418,413,41,453,460,2,3],⟨17,true,(23629/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [463,10,12],⟨49,true,(421753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,3,22,460,55],⟨129,true,(31307/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [459,469,41,15,68],⟨127,true,(2389/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,468,44,7,60],⟨249,true,(172279/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,468,458,60],⟨145,true,(193609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [457,46,28,306,470,45,64],⟨267,true,(110803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [472,10,1],⟨14,true,(379609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [41,473,413],⟨269,true,(19473/62500)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [474],⟨12,true,(379609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,367,461,1,468,25,466],⟨459,true,(235759/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,452,467,468,25,466],⟨479,true,(74947/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [465,45,301,32,16,19,472],⟨146,true,(86353/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [420,48,473,32,471,44,478],⟨469,true,(145213/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [68,416,475,32,62,22],⟨136,false,(448629/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [418,413,41,473,476,2,3],⟨17,true,(236291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [55,451,482],⟨37,false,(123947/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [477,10,12],⟨49,true,(421759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,484,44,7,60],⟨249,true,(172281/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,484,458,60],⟨145,true,(48403/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [8,29,44,482,484,451,60],⟨147,true,(27603/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [486,10,1],⟨14,true,(94903/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [488],⟨12,true,(94903/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,367,461,1,484,25,480],⟨459,true,(117881/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,false⟩) [57,28,452,482,90,64,45],⟨357,false,(158683/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,452,482,484,25,480],⟨479,true,(18737/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [420,48,473,32,485,44,492],⟨469,true,(72607/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [490,10,12],⟨49,true,(210881/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 4 9)) [8,27,44,1,494,458,60],⟨145,true,(193613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [489,415,4,29,0,41,62],⟨79,true,(184929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [495,10,1],⟨14,true,(379613/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,17,5,1,496,29,41],⟨579,true,(2081/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [57,367,461,1,494,25,493],⟨459,true,(235763/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [57,28,452,482,494,25,493],⟨479,true,(149897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [499,10,12],⟨49,true,(421763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [415,46,498],⟨359,true,(406133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [35,501,44,7,60],⟨249,true,(68913/200000)⟩⟩]

def recordsRootpppmmppm : Array Endpoint := recordsThrough seedsRootpppmmppm stepsRootpppmmppm 429

private theorem areaRootpppmmppmSlice0 :
    runArea tableRootpppmmppm (seedRecords seedsRootpppmmppm) ((stepsRootpppmmppm.drop 0).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 12) := by decide +kernel

private theorem areaRootpppmmppmSlice1 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 12) ((stepsRootpppmmppm.drop 12).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 24) := by decide +kernel

private theorem areaRootpppmmppmSlice2 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 24) ((stepsRootpppmmppm.drop 24).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 36) := by decide +kernel

private theorem areaRootpppmmppmSlice3 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 36) ((stepsRootpppmmppm.drop 36).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 48) := by decide +kernel

private theorem areaRootpppmmppmSlice4 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 48) ((stepsRootpppmmppm.drop 48).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 60) := by decide +kernel

private theorem areaRootpppmmppmSlice5 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 60) ((stepsRootpppmmppm.drop 60).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 72) := by decide +kernel

private theorem areaRootpppmmppmSlice6 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 72) ((stepsRootpppmmppm.drop 72).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 84) := by decide +kernel

private theorem areaRootpppmmppmSlice7 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 84) ((stepsRootpppmmppm.drop 84).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 96) := by decide +kernel

private theorem areaRootpppmmppmSlice8 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 96) ((stepsRootpppmmppm.drop 96).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 108) := by decide +kernel

private theorem areaRootpppmmppmSlice9 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 108) ((stepsRootpppmmppm.drop 108).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 120) := by decide +kernel

private theorem areaRootpppmmppmSlice10 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 120) ((stepsRootpppmmppm.drop 120).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 132) := by decide +kernel

private theorem areaRootpppmmppmSlice11 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 132) ((stepsRootpppmmppm.drop 132).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 144) := by decide +kernel

private theorem areaRootpppmmppmSlice12 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 144) ((stepsRootpppmmppm.drop 144).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 156) := by decide +kernel

private theorem areaRootpppmmppmSlice13 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 156) ((stepsRootpppmmppm.drop 156).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 168) := by decide +kernel

private theorem areaRootpppmmppmSlice14 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 168) ((stepsRootpppmmppm.drop 168).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 180) := by decide +kernel

private theorem areaRootpppmmppmSlice15 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 180) ((stepsRootpppmmppm.drop 180).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 192) := by decide +kernel

private theorem areaRootpppmmppmSlice16 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 192) ((stepsRootpppmmppm.drop 192).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 204) := by decide +kernel

private theorem areaRootpppmmppmSlice17 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 204) ((stepsRootpppmmppm.drop 204).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 216) := by decide +kernel

private theorem areaRootpppmmppmSlice18 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 216) ((stepsRootpppmmppm.drop 216).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 228) := by decide +kernel

private theorem areaRootpppmmppmSlice19 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 228) ((stepsRootpppmmppm.drop 228).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 240) := by decide +kernel

private theorem areaRootpppmmppmSlice20 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 240) ((stepsRootpppmmppm.drop 240).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 252) := by decide +kernel

private theorem areaRootpppmmppmSlice21 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 252) ((stepsRootpppmmppm.drop 252).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 264) := by decide +kernel

private theorem areaRootpppmmppmSlice22 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 264) ((stepsRootpppmmppm.drop 264).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 276) := by decide +kernel

private theorem areaRootpppmmppmSlice23 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 276) ((stepsRootpppmmppm.drop 276).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 288) := by decide +kernel

private theorem areaRootpppmmppmSlice24 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 288) ((stepsRootpppmmppm.drop 288).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 300) := by decide +kernel

private theorem areaRootpppmmppmSlice25 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 300) ((stepsRootpppmmppm.drop 300).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 312) := by decide +kernel

private theorem areaRootpppmmppmSlice26 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 312) ((stepsRootpppmmppm.drop 312).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 324) := by decide +kernel

private theorem areaRootpppmmppmSlice27 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 324) ((stepsRootpppmmppm.drop 324).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 336) := by decide +kernel

private theorem areaRootpppmmppmSlice28 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 336) ((stepsRootpppmmppm.drop 336).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 348) := by decide +kernel

private theorem areaRootpppmmppmSlice29 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 348) ((stepsRootpppmmppm.drop 348).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 360) := by decide +kernel

private theorem areaRootpppmmppmSlice30 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 360) ((stepsRootpppmmppm.drop 360).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 372) := by decide +kernel

private theorem areaRootpppmmppmSlice31 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 372) ((stepsRootpppmmppm.drop 372).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 384) := by decide +kernel

private theorem areaRootpppmmppmSlice32 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 384) ((stepsRootpppmmppm.drop 384).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 396) := by decide +kernel

private theorem areaRootpppmmppmSlice33 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 396) ((stepsRootpppmmppm.drop 396).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 408) := by decide +kernel

private theorem areaRootpppmmppmSlice34 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 408) ((stepsRootpppmmppm.drop 408).take 12) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 420) := by decide +kernel

private theorem areaRootpppmmppmSlice35 :
    runArea tableRootpppmmppm (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 420) ((stepsRootpppmmppm.drop 420).take 9) =
      some (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 429) := by decide +kernel

theorem recordsRootpppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppm) : RecordsHold A recordsRootpppmmppm := by
  have hsigns := signsRootpppmmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmppm_sound S hp) (ancestorsRootpppmmppm_sound S hp) seedsRootpppmmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 12) :=
    S.run_area hsigns hbase areaRootpppmmppmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 24) :=
    S.run_area hsigns h0 areaRootpppmmppmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 36) :=
    S.run_area hsigns h1 areaRootpppmmppmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 48) :=
    S.run_area hsigns h2 areaRootpppmmppmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 60) :=
    S.run_area hsigns h3 areaRootpppmmppmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 72) :=
    S.run_area hsigns h4 areaRootpppmmppmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 84) :=
    S.run_area hsigns h5 areaRootpppmmppmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 96) :=
    S.run_area hsigns h6 areaRootpppmmppmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 108) :=
    S.run_area hsigns h7 areaRootpppmmppmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 120) :=
    S.run_area hsigns h8 areaRootpppmmppmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 132) :=
    S.run_area hsigns h9 areaRootpppmmppmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 144) :=
    S.run_area hsigns h10 areaRootpppmmppmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 156) :=
    S.run_area hsigns h11 areaRootpppmmppmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 168) :=
    S.run_area hsigns h12 areaRootpppmmppmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 180) :=
    S.run_area hsigns h13 areaRootpppmmppmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 192) :=
    S.run_area hsigns h14 areaRootpppmmppmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 204) :=
    S.run_area hsigns h15 areaRootpppmmppmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 216) :=
    S.run_area hsigns h16 areaRootpppmmppmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 228) :=
    S.run_area hsigns h17 areaRootpppmmppmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 240) :=
    S.run_area hsigns h18 areaRootpppmmppmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 252) :=
    S.run_area hsigns h19 areaRootpppmmppmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 264) :=
    S.run_area hsigns h20 areaRootpppmmppmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 276) :=
    S.run_area hsigns h21 areaRootpppmmppmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 288) :=
    S.run_area hsigns h22 areaRootpppmmppmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 300) :=
    S.run_area hsigns h23 areaRootpppmmppmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 312) :=
    S.run_area hsigns h24 areaRootpppmmppmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 324) :=
    S.run_area hsigns h25 areaRootpppmmppmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 336) :=
    S.run_area hsigns h26 areaRootpppmmppmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 348) :=
    S.run_area hsigns h27 areaRootpppmmppmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 360) :=
    S.run_area hsigns h28 areaRootpppmmppmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 372) :=
    S.run_area hsigns h29 areaRootpppmmppmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 384) :=
    S.run_area hsigns h30 areaRootpppmmppmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 396) :=
    S.run_area hsigns h31 areaRootpppmmppmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 408) :=
    S.run_area hsigns h32 areaRootpppmmppmSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 420) :=
    S.run_area hsigns h33 areaRootpppmmppmSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpppmmppm stepsRootpppmmppm 429) :=
    S.run_area hsigns h34 areaRootpppmmppmSlice35
  exact h35

def factorsRootpppmmppm : List PhysicalFactor := [
   ⟨.quadArea (1,0,4,9) false (.original (.scalar 56)) [5] 497 3 25 501,[((-35304009/1000000000),[]),((-514763/1000000),[0,3]),((12089/15625),[0,12]),((514763/1000000),[3,13]),((-514763/1000000),[12])]⟩,
   ⟨.endpoint (3,4,5) true 71,[((-397963927587/1000000000000),[]),(1,[2,3]),((-1),[2,4]),((-1),[3,5]),(1,[4]),(1,[5])]⟩,
   ⟨.endpoint (3,5,7) false 491,[((158683/500000),[]),((-1),[2,4]),(1,[2,8]),(1,[4,9]),(1,[5]),((-1),[5,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,2,3) true 62,[((87975953829/100000000000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,3,4) true 113,[((-347/500),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (1,3,6) false 481,[((448629/1000000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,3,7) true 483,[((123947/250000),[]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (0,1,7) false 456,[((509717/1000000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 462,[((34687/100000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 34,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 35,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 32,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,9) true 503,[((-68913/200000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,7,9) true 41,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 473,[((-110803/1000000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 39,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,7) true 411,[((885091/1000000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,9) true 44,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 43,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,7) false 46,[((-93/1000),[]),(1,[2,4]),((-1),[2,8]),((-1),[4,9]),((-1),[5]),(1,[5,8]),(1,[9])]⟩,
   ⟨.endpoint (3,5,9) false 502,[((-406133/1000000),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) true 45,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) false 48,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (3,6,8) true 49,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 500,[((-149897/1000000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 493,[((-72607/500000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 15,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,5) false 17,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,9) true 22,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,5) false 458,[((-14697/40000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,4,7) false 487,[((-27603/250000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 25,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,5) false 495,[((-193613/1000000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,4,6) false 479,[((-86353/500000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,9) true 29,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,9) true 27,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,5,6) true 367,[((-39093/125000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 28,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,3,7) true 363,[((-64771/500000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,4,9) true 501,[((-421763/1000000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,4,5) true 10,[((-93/1000),[]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (0,1,3) false 0,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 482,[((-236291/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,6) false 2,[((-347/500),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,9) true 12,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,6,8) false 94,[((-4583/31250),[]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,6,9) true 13,[((-347/500),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (5,6,7) true 51,[((-93/1000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,9) false 413,[((-21553/200000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (0,6,4,9) [5,7] false) true,[((-93/125),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,2,3) [6,7] false) true,[((-93/125),[]),(1,[0]),((-1),[0,4]),(1,[1,2]),((-1),[1,5])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩]

def polynomialsRootpppmmppm : List Polynomial := factorsRootpppmmppm.map PhysicalFactor.polynomial

theorem factorsRootpppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppm) : ∀ p ∈ polynomialsRootpppmmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmppm_sound S hp) (signsRootpppmmppm_sound S hp) (recordsRootpppmmppm_sound S hp)
  decide +kernel

def midRootpppmmppm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((118409/1000000),(217331/500000)),((24039/100000),(599997/1000000)),((717371/1000000),(171459/200000)),((221087/1000000),(364493/500000)),((42837/200000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(262357/500000)),((10571/100000),(284719/1000000)),((52299/62500),1)]

def boxRootpppmmppm : Box := [((404761/500000),(10997/12500)),((118791/200000),(879439/1000000)),((23591/40000),(879759/1000000)),((118791/200000),(10993/12500)),((118409/1000000),(67721/200000)),((24039/100000),(122693/250000)),((788851/1000000),(171459/200000)),((69949/250000),(44037/62500)),((326379/1000000),(157413/250000)),((377337/1000000),(352299/500000)),((755193/1000000),1),((105749/1000000),(27457/62500)),((10571/100000),(66661/250000)),((469083/500000),1)]

def cutsRootpppmmppm : List Cut := [
   ⟨43,0,true,(347/500)⟩,
   ⟨41,3,true,(527473/1000000)⟩,
   ⟨28,2,true,(477429/1000000)⟩,
   ⟨4,2,true,(52759/100000)⟩,
   ⟨45,0,true,(404761/500000)⟩,
   ⟨45,6,true,(788851/1000000)⟩,
   ⟨26,9,false,(201567/250000)⟩,
   ⟨44,8,true,(53717/200000)⟩,
   ⟨7,8,false,(157413/250000)⟩,
   ⟨39,9,false,(724043/1000000)⟩,
   ⟨22,5,false,(544153/1000000)⟩,
   ⟨47,7,true,(57519/250000)⟩,
   ⟨31,5,false,(102467/200000)⟩,
   ⟨38,5,false,(123533/250000)⟩,
   ⟨24,7,false,(722227/1000000)⟩,
   ⟨40,9,true,(67811/250000)⟩,
   ⟨51,1,true,(527473/1000000)⟩,
   ⟨12,12,false,(275731/1000000)⟩,
   ⟨30,13,true,(425993/500000)⟩,
   ⟨33,3,true,(118791/200000)⟩,
   ⟨33,13,true,(469083/500000)⟩,
   ⟨8,4,false,(53561/125000)⟩,
   ⟨17,7,true,(255309/1000000)⟩,
   ⟨25,11,false,(27457/62500)⟩,
   ⟨20,7,false,(22289/31250)⟩,
   ⟨15,8,true,(3011/10000)⟩,
   ⟨23,7,false,(355923/500000)⟩,
   ⟨42,4,false,(8539/25000)⟩,
   ⟨49,9,true,(369943/1000000)⟩,
   ⟨39,9,false,(142461/200000)⟩,
   ⟨38,5,false,(98353/200000)⟩,
   ⟨51,1,true,(118791/200000)⟩,
   ⟨11,10,true,(748473/1000000)⟩,
   ⟨12,2,true,(23591/40000)⟩,
   ⟨12,12,false,(66661/250000)⟩,
   ⟨17,7,true,(69949/250000)⟩,
   ⟨17,10,true,(376777/500000)⟩,
   ⟨15,8,true,(322383/1000000)⟩,
   ⟨23,7,false,(711463/1000000)⟩,
   ⟨42,4,false,(169739/500000)⟩,
   ⟨49,9,true,(377133/1000000)⟩,
   ⟨39,9,false,(88499/125000)⟩,
   ⟨38,5,false,(7683/15625)⟩,
   ⟨24,7,false,(35317/50000)⟩,
   ⟨17,10,true,(377399/500000)⟩,
   ⟨15,8,true,(324627/1000000)⟩,
   ⟨42,4,false,(42429/125000)⟩,
   ⟨49,9,true,(377253/1000000)⟩,
   ⟨39,9,false,(176403/250000)⟩,
   ⟨38,5,false,(98201/200000)⟩,
   ⟨24,7,false,(705261/1000000)⟩,
   ⟨17,10,true,(188761/250000)⟩,
   ⟨15,8,true,(162933/500000)⟩,
   ⟨42,4,false,(33881/100000)⟩,
   ⟨49,9,true,(377319/1000000)⟩,
   ⟨39,9,false,(704951/1000000)⟩,
   ⟨38,5,false,(61357/125000)⟩,
   ⟨24,7,false,(881/1250)⟩,
   ⟨17,10,true,(755149/1000000)⟩,
   ⟨15,8,true,(32621/100000)⟩,
   ⟨42,4,false,(338679/1000000)⟩,
   ⟨49,9,true,(377337/1000000)⟩,
   ⟨39,9,false,(352353/500000)⟩,
   ⟨38,5,false,(61349/125000)⟩,
   ⟨24,7,false,(704659/1000000)⟩,
   ⟨17,10,true,(377591/500000)⟩,
   ⟨15,8,true,(326337/1000000)⟩,
   ⟨42,4,false,(338623/1000000)⟩,
   ⟨39,9,false,(352313/500000)⟩,
   ⟨38,5,false,(122693/250000)⟩,
   ⟨24,7,false,(704609/1000000)⟩,
   ⟨17,10,true,(755193/1000000)⟩,
   ⟨15,8,true,(326379/1000000)⟩,
   ⟨42,4,false,(67721/200000)⟩,
   ⟨39,9,false,(352299/500000)⟩,
   ⟨24,7,false,(44037/62500)⟩]

theorem midRootpppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppm) : midRootpppmmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmppm) : boxRootpppmmppm.Holds x := by
  have hb := midRootpppmmppm_sound S hp
  have hf := factorsRootpppmmppm_sound S hp
  have b0 : Box.Holds [((404761/500000),(10997/12500)),((118791/200000),(879439/1000000)),((52759/100000),(879759/1000000)),((118791/200000),(10993/12500)),((118409/1000000),(8539/25000)),((24039/100000),(98353/200000)),((788851/1000000),(171459/200000)),((255309/1000000),(355923/500000)),((3011/10000),(157413/250000)),((369943/1000000),(142461/200000)),((356243/500000),1),((105749/1000000),(27457/62500)),((10571/100000),(275731/1000000)),((469083/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((404761/500000),(10997/12500)),((118791/200000),(879439/1000000)),((23591/40000),(879759/1000000)),((118791/200000),(10993/12500)),((118409/1000000),(338679/1000000)),((24039/100000),(61349/125000)),((788851/1000000),(171459/200000)),((69949/250000),(881/1250)),((32621/100000),(157413/250000)),((377337/1000000),(352353/500000)),((755149/1000000),1),((105749/1000000),(27457/62500)),((10571/100000),(66661/250000)),((469083/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppmmppm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((404761/500000),(10997/12500)),((118791/200000),(879439/1000000)),((23591/40000),(879759/1000000)),((118791/200000),(10993/12500)),((118409/1000000),(67721/200000)),((24039/100000),(122693/250000)),((788851/1000000),(171459/200000)),((69949/250000),(44037/62500)),((326379/1000000),(157413/250000)),((377337/1000000),(352299/500000)),((755193/1000000),1),((105749/1000000),(27457/62500)),((10571/100000),(66661/250000)),((469083/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpppmmppm.drop 64).take 12) (by decide +kernel)
  exact b2

def combinationRootpppmmppm : Combination := ⟨[.coordinate 0 true,.coordinate 1 true,.physical 53,.coordinate 4 true,.coordinate 7 false,.coordinate 6 true,.coordinate 0 false,.physical 51,.coordinate 4 false,.coordinate 13 false,.coordinate 8 false,.coordinate 8 true,.coordinate 5 false,.coordinate 2 true,.coordinate 5 true,.coordinate 6 false,.coordinate 3 true,.coordinate 12 true,.coordinate 1 false,.coordinate 3 false,.coordinate 7 true,.coordinate 2 false,.coordinate 9 true,.coordinate 9 false,.physical 52,.coordinate 12 false,.coordinate 13 true,.physical 3,.physical 14,.physical 19,.physical 30,.physical 33,.physical 1,.physical 37,.physical 29,.physical 20,.physical 27,.physical 45,.physical 35,.physical 13,.physical 18,.physical 36,.physical 32,.physical 15,.physical 23,.physical 50,.physical 42,.physical 49,.physical 39,.physical 46,.physical 48,.physical 34,.physical 16,.physical 5,.physical 24,.physical 21,.physical 2,.physical 6,.physical 0,.physical 54,.physical 55,.physical 56,.physical 57,.physical 9,.physical 10],
   [(247,[0,1,2]),
    (74,[0,3,4]),
    (124,[0,2,5]),
    (206,[0,6,7]),
    (544,[0,8,9]),
    (848,[0,2,8]),
    (230,[0,9,10]),
    (49,[1,3,9]),
    (58,[1,2,5]),
    (131,[1,2,11]),
    (60,[1,2,8]),
    (23,[1,2,12]),
    (3,[1,9,10]),
    (42,[1,2,7]),
    (136,[3,9,13]),
    (194,[7,13,14]),
    (46,[2,5,13]),
    (58,[6,7,13]),
    (19,[9,13,15]),
    (57,[2,10,13]),
    (1,[9,16,17]),
    (313,[6,9,16]),
    (11,[9,16,18]),
    (8,[9,16,19]),
    (32,[4,9,16]),
    (392,[2,3,5]),
    (251,[3,20,21]),
    (761,[3,6,22]),
    (60,[3,7,22]),
    (147,[3,17,23]),
    (117,[3,6,6]),
    (3,[3,10,21]),
    (325,[3,4,23]),
    (147,[3,9,10]),
    (213,[2,3,10]),
    (87,[3,23,24]),
    (3,[3,9,25]),
    (48,[3,7,9]),
    (103,[14,14,19]),
    (165,[10,14,14]),
    (44,[5,10,14]),
    (325,[5,14,23]),
    (123,[5,7,14]),
    (123,[5,14,24]),
    (88,[14,18,20]),
    (31,[7,14,22]),
    (270,[6,14,17]),
    (38,[14,17,18]),
    (148,[14,17,19]),
    (5,[14,17,23]),
    (3,[14,17,25]),
    (48,[6,14,18]),
    (290,[6,14,19]),
    (52,[6,14,15]),
    (709,[6,10,14]),
    (210,[10,14,19]),
    (154,[4,7,14]),
    (566,[5,6,17]),
    (224,[5,17,21]),
    (475,[5,7,26]),
    (533,[5,6,6]),
    (5,[5,6,23]),
    (387,[5,6,7]),
    (276,[5,10,21]),
    (153,[5,7,21]),
    (225,[2,5,12]),
    (320,[5,9,23]),
    (1,[5,7,23]),
    (1,[7,11,20]),
    (60,[7,8,20]),
    (3,[7,11,21]),
    (133,[2,8,11]),
    (5,[9,11,12]),
    (5,[2,4,11]),
    (224,[2,11,25]),
    (2,[2,7,11]),
    (320,[4,17,22]),
    (3,[19,22,24]),
    (243,[2,22,25]),
    (79,[6,17,19]),
    (858,[4,6,17]),
    (297,[6,17,23]),
    (232,[15,17,23]),
    (68,[6,7,26]),
    (45,[7,21,26]),
    (101,[6,6,18]),
    (549,[6,6,10]),
    (34,[6,18,19]),
    (60,[6,10,19]),
    (20,[6,7,19]),
    (47,[6,7,8]),
    (628,[6,9,15]),
    (399,[4,6,7]),
    (131,[6,7,23]),
    (429,[2,6,25]),
    (50,[9,12,18]),
    (324,[9,15,18]),
    (11,[9,18,23]),
    (75,[4,7,21]),
    (29,[7,21,25]),
    (277,[8,9,12]),
    (165,[2,8,12]),
    (234,[8,9,15]),
    (51,[2,4,8]),
    (23,[2,8,23]),
    (12,[8,9,24]),
    (214,[2,10,12]),
    (232,[9,10,15]),
    (96,[2,10,24]),
    (3,[9,24,25]),
    (163,[2,7,25]),
    (36,[7,27]),
    (11,[9,28]),
    (75,[4,29]),
    (111,[7,30]),
    (15,[31]),
    (294,[0,31]),
    (442,[13,31]),
    (557,[5,31]),
    (1,[17,31]),
    (529,[26,31]),
    (3,[8,31]),
    (710,[12,31]),
    (783,[4,31]),
    (134,[23,31]),
    (8,[7,31]),
    (21,[24,31]),
    (110,[9,32]),
    (345,[33]),
    (304,[14,33]),
    (234,[5,33]),
    (3,[11,33]),
    (26,[22,33]),
    (757,[6,33]),
    (13,[18,33]),
    (44,[19,33]),
    (3,[25,33]),
    (14,[2,34]),
    (107,[35]),
    (354,[1,35]),
    (377,[26,35]),
    (384,[6,35]),
    (60,[8,35]),
    (92,[12,35]),
    (81,[25,35]),
    (69,[9,36]),
    (36,[1,37]),
    (289,[16,37]),
    (233,[9,38]),
    (23,[39]),
    (463,[0,39]),
    (79,[1,39]),
    (12,[13,39]),
    (275,[16,39]),
    (232,[11,39]),
    (320,[26,39]),
    (60,[8,39]),
    (242,[12,39]),
    (320,[23,39]),
    (81,[25,39]),
    (5,[14,40]),
    (3,[17,41]),
    (11,[9,41]),
    (13,[2,41]),
    (134,[9,42]),
    (123,[43]),
    (256,[13,43]),
    (232,[5,43]),
    (11,[26,43]),
    (68,[6,43]),
    (3,[19,43]),
    (147,[8,43]),
    (31,[12,43]),
    (320,[4,43]),
    (3,[25,43]),
    (348,[11,44]),
    (3,[7,45]),
    (15,[46]),
    (107,[13,46]),
    (103,[14,46]),
    (123,[5,46]),
    (26,[22,46]),
    (104,[17,46]),
    (499,[26,46]),
    (1000,[6,46]),
    (62,[4,46]),
    (150,[10,46]),
    (23,[2,47]),
    (204,[48]),
    (229,[1,48]),
    (177,[13,48]),
    (73,[14,48]),
    (320,[26,48]),
    (658,[6,48]),
    (63,[19,48]),
    (348,[8,48]),
    (224,[25,48]),
    (35,[49]),
    (55,[0,49]),
    (26,[12,49]),
    (3,[10,49]),
    (26,[24,49]),
    (75,[2,50]),
    (100,[9,51]),
    (64,[2,52]),
    (56,[7,53]),
    (166,[54]),
    (749,[0,54]),
    (57,[13,54]),
    (66,[16,54]),
    (224,[17,54]),
    (397,[12,54]),
    (165,[14,55]),
    (392,[5,55]),
    (325,[20,55]),
    (874,[6,55]),
    (60,[19,55]),
    (26,[9,56]),
    (217,[9,57]),
    (584,[9,58]),
    (69,[9,59]),
    (148,[9,60]),
    (19,[9,61]),
    (12,[2,61]),
    (79,[7,62]),
    (156,[0,63]),
    (8,[5,63]),
    (109,[6,64])]⟩

theorem terminalRootpppmmppm_checked : combinationRootpppmmppm.check polynomialsRootpppmmppm boxRootpppmmppm = true := by decide +kernel

theorem caseRootpppmmppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmppm) : False :=
  Combination.false_of_check (boxRootpppmmppm_sound S hp) (factorsRootpppmmppm_sound S hp) terminalRootpppmmppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
