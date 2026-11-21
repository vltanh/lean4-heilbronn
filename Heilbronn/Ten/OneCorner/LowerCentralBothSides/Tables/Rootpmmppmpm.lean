module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmp

/-! Exact signed and affine deductions for rootpmmppmpm. -/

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

def pathRootpmmppmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) false]

def inputRootpmmppmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((68241/500000),(617011/1000000)),((143771/1000000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(3291/5000)),((89367/250000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpm) : inputRootpmmppmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpm) (by decide +kernel) hp))) (boxRootpmmppmp_sound S (scope_sound (earlier := pathRootpmmppmp) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmpm : List SignStep := [
   .box (0,6,9) true (10903188821/250000000000),
   .box (1,4,5) false (-626641397/500000000000),
   .box (2,3,5) true (18212510793/200000000000),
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
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,3,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,5,8) true)]

def tableRootpmmppmpm : List SFact := conclusions (initial ++ pathRootpmmppmpm) traceRootpmmppmpm

theorem signsRootpmmppmpm_checked :
    replaySigns inputRootpmmppmpm (initial ++ pathRootpmmppmpm) traceRootpmmppmpm = some tableRootpmmppmpm := by decide +kernel

theorem signsRootpmmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpm) : AllHold (SFact.Holds V) tableRootpmmppmpm :=
  S.stage_signs hp (inputRootpmmppmpm_sound S hp) signsRootpmmppmpm_checked

def seedsRootpmmppmpm : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000))]

def ancestorsRootpmmppmpm : Array Endpoint := #[
   ]

theorem seedsRootpmmppmpm_checked :
    (seedsRootpmmppmpm.all (fun (b,v) => b.check inputRootpmmppmpm tableRootpmmppmpm ancestorsRootpmmppmpm v)) = true := by decide +kernel

def stepsRootpmmppmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [26,1,7],⟨156,false,(284107/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [26,17,7],⟨15,false,(191107/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [26,19,9],⟨17,false,(191107/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [26,19,3],⟨67,false,(34941/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [27,20,14],⟨126,false,(2168/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [3,7,2,8,31],⟨15,true,(66221/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,33,28],⟨17,true,(4227/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [10,19,12,14,32],⟨137,true,(105499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [5,12,8,10,6,11,25],⟨357,true,(25627/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [33,26,7],⟨156,false,(132193/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,34,26],⟨67,false,(10519/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [36,5,8],⟨37,true,(62827/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [10],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [34,7,2,8,38],⟨15,true,(18329/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,41,37],⟨17,true,(147849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [5,12,8,10,39,11,25],⟨357,true,(132359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [41,26,7],⟨156,false,(257291/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,42,26],⟨67,false,(102673/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [43,5,8],⟨37,true,(318359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [42,7,2,8,45],⟨15,true,(152507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,47,44],⟨17,true,(38247/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [5,12,8,10,46,11,25],⟨357,true,(66433/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [47,26,7],⟨156,false,(508707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,48,26],⟨67,false,(254113/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [49,5,8],⟨37,true,(159433/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [48,7,2,8,51],⟨15,true,(154989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,53,50],⟨17,true,(155209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [5,12,8,10,52,11,25],⟨357,true,(132927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [53,26,7],⟨156,false,(20249/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,54,26],⟨67,false,(101201/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [55,5,8],⟨37,true,(318927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [54,7,2,8,57],⟨15,true,(78039/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,59,56],⟨17,true,(15617/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [5,12,8,10,58,11,25],⟨357,true,(26587/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [59,26,7],⟨156,false,(31571/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,60,26],⟨67,false,(126261/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [61,5,8],⟨37,true,(63787/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [60,7,2,8,63],⟨15,true,(19569/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,65,62],⟨17,true,(78297/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [5,12,8,10,64,11,25],⟨357,true,(16617/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [65,26,7],⟨156,false,(252331/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,66,26],⟨67,false,(25231/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [67,5,8],⟨37,true,(39867/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [67,35,18],⟨135,true,(66287/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [66,7,2,8,69],⟨15,true,(78381/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,72,68],⟨17,true,(156779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [72,26,7],⟨156,false,(126113/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,73,26],⟨67,false,(100887/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [73,7,2,8,75],⟨15,true,(156853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,76,74],⟨17,true,(156861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [76,26,7],⟨156,false,(504361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,77,26],⟨67,false,(504353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [77,7,2,8,79],⟨15,true,(78447/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,80,78],⟨17,true,(156897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [80,26,7],⟨156,false,(1576/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,81,26],⟨67,false,(504317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [81,7,2,8,83],⟨15,true,(9807/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,84,82],⟨17,true,(156913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [84,26,7],⟨156,false,(252151/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,85,26],⟨67,false,(504301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [85,7,2,8,87],⟨15,true,(156919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,88,86],⟨17,true,(3923/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [88,26,7],⟨156,false,(100859/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,89,26],⟨67,false,(252147/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [89,7,2,8,91],⟨15,true,(156923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,92,90],⟨17,true,(156923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [92,26,7],⟨156,false,(504291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,93,26],⟨67,false,(504291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [93,7,2,8,95],⟨15,true,(39231/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [18,2,19,96,94],⟨17,true,(6277/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [19,97,26],⟨67,false,(504289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [97,7,2,8,98],⟨15,true,(6277/40000)⟩⟩]

def recordsRootpmmppmpm : Array Endpoint := recordsThrough seedsRootpmmppmpm stepsRootpmmppmpm 72

theorem recordsRootpmmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpm) : RecordsHold A recordsRootpmmppmpm := by
  have hsigns := signsRootpmmppmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmpm_sound S hp) records_empty seedsRootpmmppmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmpm stepsRootpmmppmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmpm stepsRootpmmppmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmpm stepsRootpmmppmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppmpm.drop 48).take 24) (by decide +kernel)
  exact h2

def factorsRootpmmppmpm : List PhysicalFactor := [
   ⟨.endpoint (0,1,7) false 30,[((191107/500000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 29,[((191107/500000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 21,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,6,8) false 22,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,6) true 23,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 24,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,3) true 10,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,9) true 13,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 11,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,5) false 71,[((-66287/200000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,4,7) false 15,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 16,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,5,6) true 17,[((-279/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 19,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 4,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,7) true 70,[((-39867/125000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 5,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,3) false 0,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,5) false 99,[((-6277/40000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 2,[((-347/500),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 8,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 9,[((-279/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,2,8,3) [6,7] false) true,[((-93/125),[]),(1,[0]),((-1),[0,1]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩]

def polynomialsRootpmmppmpm : List Polynomial := factorsRootpmmppmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpm) : ∀ p ∈ polynomialsRootpmmppmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmpm_sound S hp) (signsRootpmmppmpm_sound S hp) (recordsRootpmmppmpm_sound S hp)
  decide +kernel

def midRootpmmppmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((68241/500000),(617011/1000000)),((143771/1000000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(3291/5000)),((89367/250000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmpm : Box := [((404761/500000),(873339/1000000)),((313699/500000),(873339/1000000)),((18359/31250),(873339/1000000)),((313699/500000),(873339/1000000)),((181739/1000000),(118037/250000)),((199769/1000000),(509787/1000000)),((794651/1000000),(171459/200000)),((74347/250000),(693549/1000000)),((3022/15625),(118037/250000)),((432551/1000000),(724307/1000000)),((787169/1000000),1),((53241/500000),(105113/250000)),((139153/1000000),(192547/500000)),((18927/20000),1)]

def cutsRootpmmppmpm : List Cut := [
   ⟨18,0,true,(347/500)⟩,
   ⟨7,2,true,(87171/200000)⟩,
   ⟨12,3,true,(409631/1000000)⟩,
   ⟨12,13,true,(83653/100000)⟩,
   ⟨19,4,true,(44593/250000)⟩,
   ⟨1,4,false,(550741/1000000)⟩,
   ⟨9,5,false,(297787/500000)⟩,
   ⟨20,0,true,(404761/500000)⟩,
   ⟨20,6,true,(788851/1000000)⟩,
   ⟨0,8,false,(118037/250000)⟩,
   ⟨11,9,false,(167713/200000)⟩,
   ⟨22,9,true,(73601/200000)⟩,
   ⟨17,5,true,(21343/125000)⟩,
   ⟨14,9,false,(750299/1000000)⟩,
   ⟨10,5,false,(21933/40000)⟩,
   ⟨13,5,false,(66871/125000)⟩,
   ⟨16,9,true,(403233/1000000)⟩,
   ⟨8,12,true,(68859/500000)⟩,
   ⟨12,0,false,(874617/1000000)⟩,
   ⟨12,3,true,(625963/1000000)⟩,
   ⟨12,12,false,(78239/200000)⟩,
   ⟨12,13,true,(945099/1000000)⟩,
   ⟨19,4,true,(179421/1000000)⟩,
   ⟨1,4,false,(118037/250000)⟩,
   ⟨4,7,true,(113637/500000)⟩,
   ⟨6,11,false,(98229/200000)⟩,
   ⟨5,7,false,(698999/1000000)⟩,
   ⟨20,6,true,(79349/100000)⟩,
   ⟨17,5,true,(171201/1000000)⟩,
   ⟨14,9,false,(726517/1000000)⟩,
   ⟨13,5,false,(512421/1000000)⟩,
   ⟨25,2,false,(874617/1000000)⟩,
   ⟨23,1,true,(625963/1000000)⟩,
   ⟨24,1,false,(874617/1000000)⟩,
   ⟨26,2,true,(228207/500000)⟩,
   ⟨2,3,false,(874617/1000000)⟩,
   ⟨15,11,true,(26583/250000)⟩,
   ⟨3,10,true,(97221/125000)⟩,
   ⟨7,2,true,(293037/500000)⟩,
   ⟨8,12,true,(138853/1000000)⟩,
   ⟨12,0,false,(873601/1000000)⟩,
   ⟨12,3,true,(313549/500000)⟩,
   ⟨12,12,false,(96593/250000)⟩,
   ⟨12,13,true,(473047/500000)⟩,
   ⟨19,4,true,(17963/100000)⟩,
   ⟨4,7,true,(296263/1000000)⟩,
   ⟨4,10,true,(392247/500000)⟩,
   ⟨6,11,false,(106069/250000)⟩,
   ⟨5,7,false,(347329/500000)⟩,
   ⟨20,6,true,(794413/1000000)⟩,
   ⟨17,5,true,(49569/250000)⟩,
   ⟨14,9,false,(724751/1000000)⟩,
   ⟨13,5,false,(102133/200000)⟩,
   ⟨16,9,true,(432287/1000000)⟩,
   ⟨25,2,false,(873601/1000000)⟩,
   ⟨23,1,true,(313549/500000)⟩,
   ⟨24,1,false,(873601/1000000)⟩,
   ⟨2,3,false,(873601/1000000)⟩,
   ⟨15,11,true,(21291/200000)⟩,
   ⟨7,2,true,(367/625)⟩,
   ⟨8,12,true,(34773/250000)⟩,
   ⟨12,0,false,(174677/200000)⟩,
   ⟨12,3,true,(627337/1000000)⟩,
   ⟨12,12,false,(96339/250000)⟩,
   ⟨12,13,true,(189261/200000)⟩,
   ⟨19,4,true,(89837/500000)⟩,
   ⟨4,7,true,(297159/1000000)⟩,
   ⟨4,10,true,(786617/1000000)⟩,
   ⟨6,11,false,(210619/500000)⟩,
   ⟨5,7,false,(693777/1000000)⟩,
   ⟨20,6,true,(794609/1000000)⟩,
   ⟨21,4,true,(11327/62500)⟩,
   ⟨17,5,true,(199419/1000000)⟩,
   ⟨14,9,false,(144877/200000)⟩,
   ⟨13,5,false,(254987/500000)⟩,
   ⟨16,9,true,(86501/200000)⟩,
   ⟨25,2,false,(174677/200000)⟩,
   ⟨23,1,true,(627337/1000000)⟩,
   ⟨24,1,false,(174677/200000)⟩,
   ⟨2,3,false,(174677/200000)⟩,
   ⟨15,11,true,(53241/500000)⟩,
   ⟨7,2,true,(293719/500000)⟩,
   ⟨8,12,true,(139143/1000000)⟩,
   ⟨12,0,false,(873339/1000000)⟩,
   ⟨12,3,true,(156847/250000)⟩,
   ⟨12,12,false,(19257/50000)⟩,
   ⟨12,13,true,(18927/20000)⟩,
   ⟨4,7,true,(5947/20000)⟩,
   ⟨4,10,true,(787059/1000000)⟩,
   ⟨6,11,false,(420591/1000000)⟩,
   ⟨5,7,false,(693589/1000000)⟩,
   ⟨20,6,true,(794651/1000000)⟩,
   ⟨21,4,true,(45407/250000)⟩,
   ⟨17,5,true,(39939/200000)⟩,
   ⟨14,9,false,(724307/1000000)⟩,
   ⟨13,5,false,(101963/200000)⟩,
   ⟨16,9,true,(432551/1000000)⟩,
   ⟨25,2,false,(873339/1000000)⟩,
   ⟨23,1,true,(156847/250000)⟩,
   ⟨24,1,false,(873339/1000000)⟩,
   ⟨2,3,false,(873339/1000000)⟩,
   ⟨7,2,true,(18359/31250)⟩,
   ⟨8,12,true,(139153/1000000)⟩,
   ⟨12,3,true,(313699/500000)⟩,
   ⟨12,12,false,(192547/500000)⟩,
   ⟨4,7,true,(74347/250000)⟩,
   ⟨4,10,true,(787151/1000000)⟩,
   ⟨6,11,false,(105113/250000)⟩,
   ⟨5,7,false,(693549/1000000)⟩,
   ⟨21,4,true,(90861/500000)⟩,
   ⟨17,5,true,(199759/1000000)⟩,
   ⟨13,5,false,(509787/1000000)⟩,
   ⟨23,1,true,(313699/500000)⟩,
   ⟨4,10,true,(787169/1000000)⟩,
   ⟨21,4,true,(181739/1000000)⟩,
   ⟨17,5,true,(199769/1000000)⟩]

theorem midRootpmmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpm) : midRootpmmppmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpm) : boxRootpmmppmpm.Holds x := by
  have hb := midRootpmmppmpm_sound S hp
  have hf := factorsRootpmmppmpm_sound S hp
  have b0 : Box.Holds [((404761/500000),(874617/1000000)),((104617/250000),(879439/1000000)),((87171/200000),(874617/1000000)),((625963/1000000),(10993/12500)),((179421/1000000),(118037/250000)),((171201/1000000),(512421/1000000)),((79349/100000),(171459/200000)),((113637/500000),(698999/1000000)),((3022/15625),(118037/250000)),((403233/1000000),(726517/1000000)),((356243/500000),1),((105749/1000000),(98229/200000)),((68859/500000),(78239/200000)),((945099/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((404761/500000),(174677/200000)),((313549/500000),(873601/1000000)),((367/625),(873601/1000000)),((627337/1000000),(873601/1000000)),((17963/100000),(118037/250000)),((49569/250000),(102133/200000)),((794413/1000000),(171459/200000)),((296263/1000000),(347329/500000)),((3022/15625),(118037/250000)),((432287/1000000),(724751/1000000)),((392247/500000),1),((21291/200000),(106069/250000)),((34773/250000),(96339/250000)),((473047/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((404761/500000),(873339/1000000)),((627337/1000000),(174677/200000)),((293719/500000),(174677/200000)),((156847/250000),(174677/200000)),((45407/250000),(118037/250000)),((39939/200000),(101963/200000)),((794651/1000000),(171459/200000)),((5947/20000),(693589/1000000)),((3022/15625),(118037/250000)),((86501/200000),(724307/1000000)),((787059/1000000),1),((53241/500000),(420591/1000000)),((139143/1000000),(19257/50000)),((18927/20000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmppmpm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((404761/500000),(873339/1000000)),((313699/500000),(873339/1000000)),((18359/31250),(873339/1000000)),((313699/500000),(873339/1000000)),((181739/1000000),(118037/250000)),((199769/1000000),(509787/1000000)),((794651/1000000),(171459/200000)),((74347/250000),(693549/1000000)),((3022/15625),(118037/250000)),((432551/1000000),(724307/1000000)),((787169/1000000),1),((53241/500000),(105113/250000)),((139153/1000000),(192547/500000)),((18927/20000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmppmpm.drop 96).take 20) (by decide +kernel)
  exact b3

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
