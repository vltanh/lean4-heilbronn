module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmmmpm. -/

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

def pathRootmmmpm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) false,Bracket.fact (3,6,7) false,Bracket.fact (1,6,7) true,Bracket.fact (4,6,7) false]

def inputRootmmmpm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpm) : inputRootmmmpm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmmmpm : List SignStep := [
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,6,8),[],9,Bracket.fact (6,8,9) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨7,1,2,5,8⟩ (Bracket.fact (7,5,8) true)]

def tableRootmmmpm : List SFact := conclusions (initial ++ pathRootmmmpm) traceRootmmmpm

theorem signsRootmmmpm_checked :
    replaySigns inputRootmmmpm (initial ++ pathRootmmmpm) traceRootmmmpm = some tableRootmmmpm := by decide +kernel

theorem signsRootmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpm) : AllHold (SFact.Holds V) tableRootmmmpm :=
  S.stage_signs hp (inputRootmmmpm_sound S hp) signsRootmmmpm_checked

def seedsRootmmmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,8,9) true [6],(279/1000)),
   (.cost (2,3,4) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,8,9) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,8,9) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,4) false .box,(804609/1000000)),
   (.cap (0,1,8) false .box,(897/1000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,2,6) true .box,(813579/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,4,8) false .box,(71867/74750)),
   (.cap (0,8,9) true .box,(88440/89401)),
   (.cap (1,2,4) true .box,(897/1000)),
   (.cap (1,2,9) true .box,(897/1000)),
   (.cap (1,3,4) true .box,(157/250)),
   (.cap (1,3,8) false .box,(237203/299000)),
   (.cap (1,3,9) true .box,(157/250)),
   (.cap (1,4,8) false .box,(217171/250000)),
   (.cap (1,4,9) true .box,(37240871/74750000)),
   (.cap (1,8,9) true .box,(217171/250000)),
   (.cap (3,4,9) true .box,(21038/37375)),
   (.cap (4,6,9) false .box,(1603296057/2235025000)),
   (.cap (4,8,9) false .box,(17338304571/22350250000))]

def ancestorsRootmmmpm : Array Endpoint := #[
   ]

theorem seedsRootmmmpm_checked :
    (seedsRootmmmpm.all (fun (b,v) => b.check inputRootmmmpm tableRootmmmpm ancestorsRootmmmpm v)) = true := by decide +kernel

def stepsRootmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,4,8) 6)) [40,8,12],⟨468,false,(124171/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,13,40],⟨169,true,(24891/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [16,0,6,5,30],⟨128,true,(100879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [14,11,21,6,37],⟨249,true,(58273/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [20,11,21,10,37],⟨489,true,(58273/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [20,11,21,10,45],⟨134,true,(23587/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,3,4⟩)) [15,10,20,48,38],⟨248,true,(46591/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,9⟩)) [46,42,50,12,10],⟨689,false,(121217/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 6 8 9)) [17,11,19,8,18,10,35],⟨689,true,(110521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 8)) [8,19,12,49,10,18,36],⟨468,true,(56481/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 8)) [46,36,8,19,12,49,10],⟨269,false,(588963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,4))) [14,6,37],⟨123,true,(159/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,8))) [20,37,10],⟨138,true,(159/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [55,40,12],⟨146,false,(331361/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,47,54],⟨189,true,(60617/200000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,4,1) [5,6,7] false)) [27],⟨24,true,(217369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,4,1) [5,6,7] false)) [30],⟨14,true,(62489/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6] false)) [29],⟨29,true,(81/250)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [61],⟨13,true,(217369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [6],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,8⟩)) [6,12,48,8,40],⟨126,true,(53349/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,60,40],⟨169,true,(107299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [52,0,6,5,30],⟨128,true,(12617/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,3,4⟩)) [15,10,20,68,38],⟨248,true,(93189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 2 8 9)) [5,11,19,62,63,10,35],⟨89,true,(10931/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 4 8 9)) [10,18,50,66,11,17,42],⟨246,true,(9857/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,67,54],⟨189,true,(15541/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,72,40],⟨169,true,(13723/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [69,0,6,5,30],⟨128,true,(50469/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,8⟩)) [69,62,10,61,35],⟨48,true,(4529/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,7⟩)) [71,9,23,6,59],⟨247,true,(111221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,73,54],⟨189,true,(62661/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,8⟩)) [74,62,10,0,35],⟨18,true,(229923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,8⟩)) [6,12,74,8,40],⟨126,true,(106717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,77,40],⟨169,true,(55291/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,80,54],⟨189,true,(314103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,6⟩)) [79,62,8,0,35],⟨16,true,(6353/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,81,40],⟨169,true,(55419/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,83,54],⟨189,true,(314359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,84,40],⟨169,true,(2773/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,85,54],⟨189,true,(314441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,86,40],⟨169,true,(110947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,87,54],⟨189,true,(78617/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,88,40],⟨169,true,(22191/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,89,54],⟨189,true,(78619/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,90,40],⟨169,true,(55479/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,91,54],⟨189,true,(314479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,8,9⟩)) [11,12,8,92,40],⟨169,true,(110959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [18,79,93],⟨129,true,(77669/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [12,93,54],⟨189,true,(3931/12500)⟩⟩]

def recordsRootmmmpm : Array Endpoint := recordsThrough seedsRootmmmpm stepsRootmmmpm 50

theorem recordsRootmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpm) : RecordsHold A recordsRootmmmpm := by
  have hsigns := signsRootmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmmmpm_sound S hp) records_empty seedsRootmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmmmpm stepsRootmmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmmmpm stepsRootmmmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootmmmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootmmmpm stepsRootmmmpm 50) :=
    S.run_area hsigns h1 (ss := (stepsRootmmmpm.drop 48).take 2) (by decide +kernel)
  exact h2

def factorsRootmmmpm : List PhysicalFactor := [
   ⟨.quadArea (0,2,6,1) false (.original (.scalar 31)) [5] 4 0 82 79,[((-677973101/62500000000),[]),((364579/1000000),[0,1]),((449/1000),[0,6])]⟩,
   ⟨.quadArea (9,1,0,2) true (.original (.scalar 36)) [5,6] 2 94 63 0,[((-7223217/250000000),[]),((93/125),[0,1]),((153/1000),[0,12])]⟩,
   ⟨.quadArea (3,4,1,2) true (.original (.scalar 65)) [6,7] 51 14 57 6,[((-122443591/250000000),[]),((481/1000),[0]),((-787/1000),[0,1]),((153/500),[0,3]),((787/1000),[1]),((481/1000),[2,3])]⟩,
   ⟨.quadArea (9,1,8,3) true (.original (.scalar 39)) [6] 95 7 22 58,[((-14787/1000000),[]),((449/1000),[0]),((-157/250),[0,10]),((179/1000),[0,12]),((449/1000),[2,10]),((179/1000),[10,13]),((-449/1000),[11]),((-179/1000),[11,12])]⟩,
   ⟨.quadArea (4,9,1,6) false (.original (.scalar 41)) [7] 11 24 8 93,[((-8649/1000000),[]),((449/1000),[0,3]),((-449/1000),[0,6]),((-37240871/74750000),[3,7]),((3678121/74750000),[3,13]),((37240871/74750000),[6]),((-3678121/74750000),[6,13]),((3678121/74750000),[7,12]),((-3678121/74750000),[12])]⟩,
   ⟨.quadArea (4,9,1,6) true (.original (.scalar 44)) [7] 11 24 8 93,[((-8649/1000000),[]),((-74971229/279378125),[0,3]),((-449/1000),[0,6]),((1603296057/2235025000),[0,12]),((74971229/279378125),[3,13]),((449/1000),[6,13]),((-449/1000),[7,12]),((-74971229/279378125),[12])]⟩,
   ⟨.quadArea (9,1,6,4) true (.original (.scalar 41)) [7] 93 11 24 8,[((-10319187/1000000000),[]),((449/1000),[0,3]),((-37240871/74750000),[0,6]),((3678121/74750000),[0,12]),((-449/1000),[3,7]),((449/1000),[6]),((3678121/74750000),[6,13]),((-3678121/74750000),[7,12])]⟩,
   ⟨.endpoint (2,3,4) true 65,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,6,9) false 56,[((588963/1000000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,4,8) false 33,[((71867/74750),[]),(1,[3,11]),((-1),[10])]⟩,
   ⟨.endpoint (0,1,3) false 26,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (6,8,9) true 53,[((121217/200000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (2,3,8) false 15,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,7) true 76,[((-111221/1000000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,8) false 69,[((-93189/1000000),[]),((-1),[1]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (2,6,8) false 17,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) false 18,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 20,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,7) false 23,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,4) true 6,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,4,8) false 10,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 11,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 8,[((-279/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,6,8) false 12,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,4) true 61,[((-217369/1000000),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,8) true 5,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,3) false 64,[((-217369/1000000),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,8,9) true 70,[((-10931/40000),[]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (1,2,8,3,4) true true (.original (.scalar 37)),[((1023/1000),[0]),((-157/250),[0,1]),((-79/200),[0,3]),((-79/200),[1]),((1023/1000),[1,2])]⟩,
   ⟨.pentagon (4,1,0,2,3) true false (.original (.scalar 37)),[((-79/200),[]),((1023/1000),[0]),((-1023/1000),[0,1]),((79/200),[1]),((157/250),[1,2]),((79/200),[2,3])]⟩,
   ⟨.pentagon (2,8,3,1,0) true false (.original (.scalar 32)),[((-603/1000),[0,1]),((1023/1000),[0,10])]⟩,
   ⟨.pentagon (0,2,8,9,1) true false (.original (.scalar 25)),[((-1023/1000),[0,1]),((804609/1000000),[0,12]),((1023/1000),[1,13])]⟩,
   ⟨.pentagon (4,9,1,0,3) true false (.original (.scalar 43)),[((-137573/299000),[]),((137573/299000),[2,3]),((-1023/1000),[2,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (0,8,3,9,1) true true (.original (.scalar 29)),[((-603/1000),[0,10]),((1023/1000),[10,13]),((-1023/1000),[11,12])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.quadSupport (0,2,6,1) false (.original (.scalar 31)) [5] (.standard 0),[((274179/1000000),[0,1]),((2697/5000),[0,6])]⟩,
   ⟨.quadSupport (1,0,2,8) true (.original (.scalar 28)) [5] (.standard 0),[((447/1250),[0,1]),((2697/5000),[1,11])]⟩,
   ⟨.quadSupport (0,8,4,1) false (.original (.scalar 33)) [6,7] (.opposite [] [6,7] (139/10)),[((12927/10000),[0,3]),((-990493/2990000),[0,10])]⟩,
   ⟨.quadSupport (0,8,9,1) false (.original (.scalar 34)) [6] (.opposite [] [6] (149/20)),[((529970343/1788020000),[0,10]),((13857/20000),[0,12])]⟩,
   ⟨.quadSupport (9,1,2,8) false (.original (.scalar 36)) [6] (.standard 0),[((-447/1250),[0,10]),((447/1250),[0,12]),((2697/5000),[1,11]),((-2697/5000),[1,13]),((897/1000),[10,13]),((-897/1000),[11,12])]⟩,
   ⟨.quadSupport (9,1,2,8) true (.original (.scalar 42)) [6] (.standard 0),[((-217171/250000),[0,1]),((2697/5000),[0,10]),((82321/250000),[0,12]),((2697/5000),[1,11]),((82321/250000),[1,13])]⟩,
   ⟨.quadSupport (6,4,9,1) false (.original (.scalar 44)) [7] (.standard 0),[((99430893/558756250),[0,3]),((-1603296057/2235025000),[0,6]),((2697/5000),[0,12]),((-99430893/558756250),[3,7]),((99430893/558756250),[6]),((2697/5000),[6,13]),((-2697/5000),[7,12])]⟩,
   ⟨.quadSupport (4,9,1,6) true (.original (.scalar 44)) [7] (.opposite [7] [] (149/20)),[((-219035943/8940100000),[0,3]),((-13857/20000),[0,6]),((1603296057/2235025000),[0,12]),((219035943/8940100000),[3,13]),((13857/20000),[6,13]),((-13857/20000),[7,12]),((-219035943/8940100000),[12])]⟩]

def polynomialsRootmmmpm : List Polynomial := factorsRootmmmpm.map PhysicalFactor.polynomial

theorem factorsRootmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpm) : ∀ p ∈ polynomialsRootmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmmmpm_sound S hp) (signsRootmmmpm_sound S hp) (recordsRootmmmpm_sound S hp)
  decide +kernel

def midRootmmmpm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmmmpm : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((93/250),(879759/1000000)),((8257/15625),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(88351/125000)),((222379/1000000),(329591/500000)),((174723/1000000),(182493/250000)),((114639/500000),(432719/500000)),((690737/1000000),1),((105749/1000000),(137761/500000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootmmmpm : List Cut := [
   ⟨25,11,true,(105749/1000000)⟩,
   ⟨28,12,true,(10571/100000)⟩,
   ⟨7,3,true,(380947/1000000)⟩,
   ⟨19,3,true,(131169/250000)⟩,
   ⟨20,11,false,(69073/250000)⟩,
   ⟨26,5,true,(105749/1000000)⟩,
   ⟨29,4,true,(10571/100000)⟩,
   ⟨22,7,false,(778403/1000000)⟩,
   ⟨16,6,false,(723949/1000000)⟩,
   ⟨23,7,true,(39591/200000)⟩,
   ⟨18,8,false,(399037/500000)⟩,
   ⟨13,8,false,(768219/1000000)⟩,
   ⟨31,1,true,(131169/250000)⟩,
   ⟨32,0,true,(131169/250000)⟩,
   ⟨12,10,true,(687521/1000000)⟩,
   ⟨19,3,true,(526003/1000000)⟩,
   ⟨20,11,false,(276023/1000000)⟩,
   ⟨22,7,false,(330747/500000)⟩,
   ⟨16,6,false,(28617/40000)⟩,
   ⟨23,7,true,(209603/1000000)⟩,
   ⟨18,8,false,(146771/200000)⟩,
   ⟨31,1,true,(526003/1000000)⟩,
   ⟨32,0,true,(526003/1000000)⟩,
   ⟨12,10,true,(688689/1000000)⟩,
   ⟨19,3,true,(105379/200000)⟩,
   ⟨20,11,false,(275841/1000000)⟩,
   ⟨22,7,false,(82541/125000)⟩,
   ⟨16,6,false,(355623/500000)⟩,
   ⟨23,7,true,(53859/250000)⟩,
   ⟨18,8,false,(91507/125000)⟩,
   ⟨31,1,true,(105379/200000)⟩,
   ⟨32,0,true,(105379/200000)⟩,
   ⟨12,10,true,(344737/500000)⟩,
   ⟨19,3,true,(131873/250000)⟩,
   ⟨20,11,false,(275719/1000000)⟩,
   ⟨22,7,false,(659757/1000000)⟩,
   ⟨16,6,false,(709153/1000000)⟩,
   ⟨23,7,true,(109271/500000)⟩,
   ⟨18,8,false,(73111/100000)⟩,
   ⟨31,1,true,(131873/250000)⟩,
   ⟨32,0,true,(131873/250000)⟩,
   ⟨12,10,true,(689999/1000000)⟩,
   ⟨19,3,true,(52789/100000)⟩,
   ⟨20,11,false,(275637/1000000)⟩,
   ⟨22,7,false,(659471/1000000)⟩,
   ⟨16,6,false,(708039/1000000)⟩,
   ⟨23,7,true,(44059/200000)⟩,
   ⟨18,8,false,(91323/125000)⟩,
   ⟨31,1,true,(52789/100000)⟩,
   ⟨32,0,true,(52789/100000)⟩,
   ⟨12,10,true,(690349/1000000)⟩,
   ⟨19,3,true,(105631/200000)⟩,
   ⟨20,11,false,(137791/500000)⟩,
   ⟨22,7,false,(659319/1000000)⟩,
   ⟨16,6,false,(70741/100000)⟩,
   ⟨23,7,true,(110667/500000)⟩,
   ⟨18,8,false,(730277/1000000)⟩,
   ⟨31,1,true,(105631/200000)⟩,
   ⟨32,0,true,(105631/200000)⟩,
   ⟨12,10,true,(345291/500000)⟩,
   ⟨19,3,true,(528331/1000000)⟩,
   ⟨20,11,false,(137773/500000)⟩,
   ⟨22,7,false,(659233/1000000)⟩,
   ⟨16,6,false,(707037/1000000)⟩,
   ⟨23,7,true,(8879/40000)⟩,
   ⟨18,8,false,(730089/1000000)⟩,
   ⟨31,1,true,(528331/1000000)⟩,
   ⟨32,0,true,(528331/1000000)⟩,
   ⟨12,10,true,(690737/1000000)⟩,
   ⟨19,3,true,(8257/15625)⟩,
   ⟨20,11,false,(137761/500000)⟩,
   ⟨22,7,false,(329591/500000)⟩,
   ⟨16,6,false,(88351/125000)⟩,
   ⟨23,7,true,(222379/1000000)⟩,
   ⟨18,8,false,(182493/250000)⟩,
   ⟨31,1,true,(8257/15625)⟩,
   ⟨32,0,true,(8257/15625)⟩]

theorem midRootmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpm) : midRootmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpm) : boxRootmmmpm.Holds x := by
  have hb := midRootmmmpm_sound S hp
  have hf := factorsRootmmmpm_sound S hp
  have b0 : Box.Holds [((105379/200000),(10997/12500)),((105379/200000),(879439/1000000)),((93/250),(879759/1000000)),((105379/200000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(355623/500000)),((53859/250000),(82541/125000)),((174723/1000000),(91507/125000)),((114639/500000),(432719/500000)),((688689/1000000),1),((105749/1000000),(275841/1000000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmmmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((105631/200000),(10997/12500)),((105631/200000),(879439/1000000)),((93/250),(879759/1000000)),((528331/1000000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(707037/1000000)),((110667/500000),(659233/1000000)),((174723/1000000),(730277/1000000)),((114639/500000),(432719/500000)),((345291/500000),1),((105749/1000000),(137773/500000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmmmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((93/250),(879759/1000000)),((8257/15625),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(88351/125000)),((222379/1000000),(329591/500000)),((174723/1000000),(182493/250000)),((114639/500000),(432719/500000)),((690737/1000000),1),((105749/1000000),(137761/500000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootmmmpm.drop 64).take 13) (by decide +kernel)
  exact b2

def combinationRootmmmpm : Combination := ⟨[.coordinate 12 false,.physical 32,.coordinate 0 true,.coordinate 0 false,.coordinate 3 false,.coordinate 1 false,.coordinate 1 true,.coordinate 7 true,.physical 33,.coordinate 2 true,.physical 31,.coordinate 3 true,.coordinate 12 true,.coordinate 13 false,.coordinate 6 true,.coordinate 11 true,.coordinate 10 false,.coordinate 11 false,.coordinate 10 true,.coordinate 7 false,.physical 27,.coordinate 13 true,.coordinate 6 false,.coordinate 2 false,.physical 24,.physical 25,.physical 10,.physical 9,.physical 30,.physical 12,.physical 14,.physical 17,.physical 20,.physical 21,.physical 15,.physical 16,.physical 8,.physical 23,.physical 11,.physical 41,.physical 0,.physical 42,.physical 1,.physical 43,.physical 44,.physical 2,.physical 45,.physical 46,.physical 3,.physical 40,.physical 47,.physical 4,.physical 48,.physical 5,.physical 6,.physical 36,.physical 37,.physical 35,.physical 39,.physical 38,.physical 34],
   [(240,[0,1]),
    (15,[2,3,4]),
    (52,[2,4,5]),
    (2,[6,7,8]),
    (22,[3,9,10]),
    (22,[1,5,9]),
    (15,[11,12,13]),
    (27,[14,15,16]),
    (136,[3,14,16]),
    (80,[5,14,16]),
    (2,[13,14,16]),
    (121,[10,14,17]),
    (8,[1,5,7]),
    (27,[7,16,16]),
    (88,[7,8,16]),
    (61,[8,18,19]),
    (68,[10,18,19]),
    (20,[8,16,18]),
    (8,[0,1,18]),
    (50,[10,18,20]),
    (24,[8,10,18]),
    (9,[10,15,15]),
    (29,[3,12,15]),
    (160,[4,5,15]),
    (144,[5,15,19]),
    (20,[5,15,16]),
    (22,[4,15,19]),
    (50,[1,4,15]),
    (4,[0,15,19]),
    (164,[3,12,12]),
    (440,[3,5,12]),
    (285,[3,4,12]),
    (35,[3,12,19]),
    (117,[10,21,21]),
    (242,[3,10,21]),
    (117,[5,10,21]),
    (20,[4,10,21]),
    (40,[10,19,21]),
    (811,[10,16,21]),
    (20,[1,16,21]),
    (123,[10,17,21]),
    (166,[3,5,22]),
    (20,[3,5,8]),
    (66,[3,4,22]),
    (622,[3,4,16]),
    (72,[1,3,4]),
    (7,[3,16,16]),
    (156,[3,10,16]),
    (77,[5,19,23]),
    (70,[5,8,19]),
    (117,[5,10,19]),
    (8,[0,5,16]),
    (29,[5,13,17]),
    (26,[13,16,23]),
    (127,[10,17,23]),
    (73,[0,1,23]),
    (118,[13,23,24]),
    (25,[4,10,19]),
    (124,[0,4,13]),
    (2,[4,10,20]),
    (80,[1,16,22]),
    (122,[1,17,22]),
    (41,[13,22,24]),
    (2,[0,16,19]),
    (4,[13,16,19]),
    (49,[1,16,19]),
    (41,[0,1,19]),
    (20,[13,19,24]),
    (784,[13,16,24]),
    (11,[1,16,20]),
    (819,[0,10,17]),
    (25,[0,0,20]),
    (613,[0,10,20]),
    (141,[0,1,20]),
    (78,[25]),
    (361,[14,25]),
    (107,[21,25]),
    (39,[23,25]),
    (813,[0,25]),
    (62,[25,26]),
    (53,[13,27]),
    (167,[1,27]),
    (115,[1,28]),
    (19,[29]),
    (118,[21,29]),
    (59,[3,29]),
    (24,[4,29]),
    (149,[19,29]),
    (20,[16,29]),
    (9,[17,29]),
    (24,[24,29]),
    (97,[8,30]),
    (9,[15,31]),
    (92,[13,31]),
    (20,[1,31]),
    (819,[0,32]),
    (39,[8,32]),
    (11,[2,33]),
    (304,[14,33]),
    (1000,[16,33]),
    (166,[0,33]),
    (115,[20,33]),
    (20,[13,34]),
    (88,[35]),
    (2,[18,35]),
    (4,[17,35]),
    (205,[24,35]),
    (65,[20,35]),
    (80,[10,36]),
    (106,[37]),
    (121,[11,37]),
    (24,[21,37]),
    (27,[16,37]),
    (259,[24,37]),
    (41,[26,37]),
    (140,[1,38]),
    (75,[1,39]),
    (133,[13,40]),
    (91,[13,41]),
    (22,[13,42]),
    (180,[13,43]),
    (31,[13,44]),
    (192,[13,45]),
    (8,[1,46]),
    (36,[1,47]),
    (1,[1,48]),
    (52,[49]),
    (189,[18,49]),
    (22,[15,49]),
    (304,[12,49]),
    (121,[21,49]),
    (186,[5,49]),
    (11,[4,49]),
    (80,[10,50]),
    (85,[13,51]),
    (255,[10,52]),
    (11,[10,53]),
    (85,[13,54]),
    (27,[10,55]),
    (114,[13,56]),
    (10,[1,57]),
    (12,[1,58]),
    (71,[1,59]),
    (7,[10,60])]⟩

theorem terminalRootmmmpm_checked : combinationRootmmmpm.check polynomialsRootmmmpm boxRootmmmpm = true := by decide +kernel

theorem caseRootmmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmmmpm) : False :=
  Combination.false_of_check (boxRootmmmpm_sound S hp) (factorsRootmmmpm_sound S hp) terminalRootmmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
