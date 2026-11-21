module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppp

/-! Exact signed and affine deductions for rootpmmpmpppp. -/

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

def pathRootpmmpmpppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) true,Bracket.fact (1,7,8) true,Bracket.fact (3,6,7) true]

def inputRootpmmpmpppp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((7549/20000),(19669/25000)),((124261/500000),(325967/500000)),((317247/1000000),(177809/250000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootpmmpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppp) : inputRootpmmpmpppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppp) (by decide +kernel) hp))) (boxRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpppp : List SignStep := [
   .box (0,5,9) true (-4356026607/500000000000),
   .box (0,6,9) true (-752963343/50000000000),
   .box (1,3,5) false (-31586837347/125000000000),
   .box (1,3,7) false (17658326551/250000000000),
   .box (1,4,5) false (-25169907947/100000000000),
   .box (1,5,6) true (15765315787/250000000000),
   .box (1,5,8) true (3869551061/50000000000),
   .box (2,3,5) true (-14633819403/125000000000),
   .box (2,4,5) true (-10603357653/100000000000),
   .box (2,4,7) true (804410577/50000000000),
   .box (2,5,6) false (6147238313/125000000000),
   .box (3,5,9) false (-1699373843/7812500000),
   .box (3,7,9) false (2635789601/250000000000),
   .box (4,5,8) true (-24738158371/250000000000),
   .box (4,7,8) true (-29256477899/1000000000000),
   .box (5,6,9) true (18564118297/250000000000),
   .box (5,8,9) true (669497479/100000000000),
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (156372169151/250000000000) .box,
   .capacity ⟨(1,2,8),[7],6,Bracket.fact (8,1,6) false⟩ true (167209533/250000000) .box,
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨6,0,1,2,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) true),
   .plucker ⟨7,0,2,3,5⟩ (Bracket.fact (7,3,5) false),
   .extreme 8 3 true ⟨(5,6,7),[],3,Bracket.fact (5,6,3) false⟩,
   .capacity ⟨(0,1,6),[7],5,Bracket.fact (6,0,5) true⟩ false (216212017/312500000) .box]

def tableRootpmmpmpppp : List SFact := conclusions (initial ++ pathRootpmmpmpppp) traceRootpmmpmpppp

theorem signsRootpmmpmpppp_checked :
    replaySigns inputRootpmmpmpppp (initial ++ pathRootpmmpmpppp) traceRootpmmpmpppp = some tableRootpmmpmpppp := by decide +kernel

theorem signsRootpmmpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppp) : AllHold (SFact.Holds V) tableRootpmmpmpppp :=
  S.stage_signs hp (inputRootpmmpmpppp_sound S hp) signsRootpmmpmpppp_checked

def seedsRootpmmpmpppp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.cost (0,1,3) false [6,7],(347/500)),
   (.floor (0,1,7) false,(43118567/250000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(106198309/250000000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,9) true [6,7],(347/500)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,3,5) false [6,7],(347/500)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) false [6],(279/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 0,(60101/500000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,5,9) false [6,7],(347/500)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,7,9) false [6],(279/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(216212017/312500000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (1,2,3) true .box,(439879653/500000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,6) true .box,(15684153041/25000000000)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.cap (1,3,7) false .box,(281256375739/500000000000)),
   (.cap (3,5,9) false .box,(785266397867/1000000000000))]

def ancestorsRootpmmpmpppp : Array Endpoint := #[
   recordAt recordsGlobalFinal 137]

theorem seedsRootpmmpmpppp_checked :
    (seedsRootpmmpmpppp.all (fun (b,v) => b.check inputRootpmmpmpppp tableRootpmmpmpppp ancestorsRootpmmpmpppp v)) = true := by decide +kernel

theorem ancestorsRootpmmpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppp) : RecordsHold A ancestorsRootpmmpmpppp := by
  intro i hi
  have h : i < 1 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppp) (by decide +kernel) hp)) 137

def stepsRootpmmpmpppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [30,18,2],⟨37,false,(214143/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [33,15,18],⟨237,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [9,2,1,12,31],⟨37,true,(29117/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [7,8,6,10,32],⟨59,true,(166841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [15,1,18,0,33],⟨17,true,(45221/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,7⟩)) [40,34,20,15,13],⟨247,false,(7841/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,7⟩)) [18,8,16,41,30],⟨357,true,(121369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,7⟩)) [25,1,17,41,37],⟨36,true,(66997/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [45,17,25,16,37],⟨356,true,(33701/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,9⟩)) [24,17,47,19,36],⟨369,true,(104321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [25,43,18,12,39],⟨167,true,(1371/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,9⟩)) [23,18,26,15,40],⟨179,true,(102201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [46,15,25,0,12,13,35],⟨37,true,(194137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 5 7 9)) [11,19,27,1,42,18,36],⟨79,true,(9873/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 3 6 7)) [25,5,12,20,51,21,44],⟨36,true,(37387/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [17,53,30],⟨16,false,(159303/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [18,51,43],⟨13,true,(349621/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [51,30,43],⟨137,false,(229759/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [23,15,50],⟨129,true,(288201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [25,17,49],⟨137,true,(924/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [30,58,51,43,30],⟨17,false,(389943/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,2,true⟩) [30,58,51,43,29,32],⟨27,false,(513663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,1,2,true⟩) [30,58,51,43,0,33],⟨127,false,(228069/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,2,3,false⟩) [30,58,51,43,4,13],⟨237,true,(147957/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,true⟩) [54,49,12,43,8,16,47],⟨357,true,(48887/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [60,22,11,6,3,57,50],⟨159,true,(130007/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,1,true⟩) [33,62,58,15,0,55],⟨17,true,(235791/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,5,false⟩) [33,62,58,15,14,16],⟨157,true,(104619/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,3,true⟩) [33,62,58,15,33],⟨237,false,(12277/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,4,true⟩) [33,62,58,15,34,20],⟨247,false,(478157/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,9,false⟩) [36,63,66,58,19,24],⟨379,true,(295483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,0,1,false⟩) [56,25,49,17,30,59],⟨16,false,(602577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,1,2,true⟩) [56,25,49,17,33,61],⟨126,false,(71227/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,2,7,false⟩) [56,25,49,17,15,67],⟨267,false,(273483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,2,false⟩) [38,27,69,63,4,6,7],⟨27,true,(70489/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,1,5,false⟩) [38,27,69,63,16,64],⟨157,true,(22913/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,3,9,true⟩) [38,27,69,63,38],⟨379,false,(496719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,7),6,0,2,false⟩) [75,28,48,25,4,73,7],⟨26,true,(77169/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [58,51,65],⟨13,true,(90701/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [30,51,65],⟨137,false,(56229/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [30,58,65],⟨37,false,(348289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [15,77,58,0,33],⟨17,true,(119289/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [62,17,25,13,78],⟨236,true,(102329/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [63,17,25,16,78],⟨356,true,(45977/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,9⟩)) [24,17,82,19,36],⟨369,true,(55973/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,7⟩)) [81,12,25,76,72],⟨36,true,(40161/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [25,80,58,12,79],⟨167,true,(142657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,9⟩)) [69,12,25,52,79],⟨679,true,(3027/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 3 7)) [13,12,58,76,15,84,70],⟨237,true,(40929/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [84,15,25,0,12,13,71],⟨37,true,(224649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 3 6 7)) [25,5,12,20,88,21,68],⟨36,true,(101061/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [0,25,15,89,73,17,59],⟨236,true,(230319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [17,89,30],⟨16,false,(292319/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [58,88,80],⟨13,true,(758907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [88,30,80],⟨137,false,(416533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [87,15,58],⟨123,true,(44757/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [25,17,85],⟨137,true,(328657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [30,95,88,80,30],⟨17,false,(163227/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [91,85,12,80,4,94,90],⟨237,true,(44381/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,true⟩) [91,85,12,80,8,16,82],⟨357,true,(2257/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,1,true⟩) [33,97,95,15,0,92],⟨17,true,(32519/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,3,true⟩) [33,97,95,15,33],⟨237,false,(458103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,9,false⟩) [36,98,74,95,19,24],⟨379,true,(329733/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,0,1,false⟩) [93,25,85,17,30,96],⟨16,false,(279899/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,0,3,false⟩) [93,25,85,17,92,88],⟨36,true,(549/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,2,7,false⟩) [93,25,85,17,15,100],⟨267,false,(29097/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,2,false⟩) [38,27,101,98,4,6,7],⟨27,true,(305033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,3,9,true⟩) [38,27,101,98,38],⟨379,false,(466567/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,7),6,0,2,false⟩) [106,86,83,25,4,105,7],⟨26,true,(103411/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [95,88,99],⟨13,true,(406729/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [30,88,99],⟨137,false,(394959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [30,95,99],⟨37,false,(290951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [102,99,12],⟨167,false,(103323/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [102,85,12],⟨17,false,(324141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [97,15,95],⟨123,true,(155341/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [103,99,108,12,102],⟨37,true,(118597/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [113,114,95,4,30],⟨237,true,(368101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [115,17,25,113,109],⟨236,true,(67391/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,7⟩)) [116,12,25,107,104],⟨36,true,(272959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [15,114,95,105,112],⟨237,true,(47167/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [15,114,95,105,100],⟨17,true,(16687/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [25,119,95,12,110],⟨167,true,(95197/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [118,12,25,105,110],⟨267,true,(218113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [104,110,25,105,12],⟨237,false,(52901/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,6⟩)) [122,111,25,15,121],⟨137,false,(72261/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 1 3 6 7)) [17,105,25,0,120,4,123],⟨26,true,(213169/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 3 7)) [122,102,95,124,15,117,12],⟨123,false,(95977/125000)⟩⟩]

def recordsRootpmmpmpppp : Array Endpoint := recordsThrough seedsRootpmmpmpppp stepsRootpmmpmpppp 87

theorem recordsRootpmmpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppp) : RecordsHold A recordsRootpmmpmpppp := by
  have hsigns := signsRootpmmpmpppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpppp_sound S hp) (ancestorsRootpmmpmpppp_sound S hp) seedsRootpmmpmpppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpppp stepsRootpmmpmpppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmpppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpppp stepsRootpmmpmpppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmpppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpppp stepsRootpmmpmpppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmpppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpppp stepsRootpmmpmpppp 87) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmpppp.drop 72).take 15) (by decide +kernel)
  exact h3

def endRootpmmpmpppp : ScalarEnd := .interval 113 125

theorem terminalRootpmmpmpppp_checked : endRootpmmpmpppp.check tableRootpmmpmpppp recordsRootpmmpmpppp = true := by decide +kernel

theorem caseRootpmmpmpppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmpppp) : False :=
  S.scalar_end (signsRootpmmpmpppp_sound S hp) (recordsRootpmmpmpppp_sound S hp) terminalRootpmmpmpppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
