module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmmmmpm. -/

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

def pathRootpmmmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) false,Bracket.fact (1,7,8) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) false]

def inputRootpmmmmpm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmpm) : inputRootpmmmmpm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmmmmpm : List SignStep := [
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,7),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,3,7) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,8) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨6,0,1,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmmmmpm : List SFact := conclusions (initial ++ pathRootpmmmmpm) traceRootpmmmmpm

theorem signsRootpmmmmpm_checked :
    replaySigns inputRootpmmmmpm (initial ++ pathRootpmmmmpm) traceRootpmmmmpm = some tableRootpmmmmpm := by decide +kernel

theorem signsRootpmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmpm) : AllHold (SFact.Holds V) tableRootpmmmmpm :=
  S.stage_signs hp (inputRootpmmmmpm_sound S hp) signsRootpmmmmpm_checked

def seedsRootpmmmmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(93/250)),
   (.floor (0,1,4) false,(8649/62500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,8) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(93/250)),
   (.cost (1,2,5) false [],(93/1000)),
   (.floor (1,3,4) true,(103/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6],(279/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (2,8,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (5,7,8) false [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,6) false .box,(813579/1000000)),
   (.cap (0,1,8) false .box,(897/1000)),
   (.cap (0,3,8) false .box,(237203/299000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,3,8) false .box,(237203/299000)),
   (.cap (1,4,8) false .box,(217171/250000))]

def ancestorsRootpmmmmpm : Array Endpoint := #[
   ]

theorem seedsRootpmmmmpm_checked :
    (seedsRootpmmmmpm.all (fun (b,v) => b.check inputRootpmmmmpm tableRootpmmmmpm ancestorsRootpmmmmpm v)) = true := by decide +kernel

def stepsRootpmmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [42,23,14],⟨17,false,(627579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [48,22,13],⟨15,false,(441579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [45,28,19],⟨126,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [46,38,24],⟨136,false,(210661/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [46,38,19],⟨168,false,(303661/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [3,14,4,13,48],⟨56,true,(7289/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,8,9⟩)) [18,27,20,21,47],⟨139,true,(107379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,8⟩)) [20,23,19,25,52],⟨137,true,(60257/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [29,6,20,12,44],⟨128,true,(114063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [32,54,34,55,33,20,45],⟨789,true,(4779/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 3 8)) [8,24,29,4,12,19,50],⟨38,true,(157243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 1 6 7)) [23,8,14,15,5,28,42],⟨237,true,(63521/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 1 6 8)) [4,29,24,8,6,28,45],⟨68,true,(71961/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 1 6 7)) [23,58,14,20,5,38,42],⟨378,true,(129197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [25,26,57],⟨189,true,(14079/50000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [15],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,6,8⟩)) [12,4,0,60,43],⟨26,true,(58359/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [15,25,56,55,46],⟨127,true,(24671/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,8,9⟩)) [18,62,20,21,47],⟨139,true,(21537/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [32,66,34,55,33,20,45],⟨789,true,(23903/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 2 6)) [0,40,64,25,4,32,50],⟨78,true,(17817/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [33,65,26],⟨129,true,(71171/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [25,26,67],⟨189,true,(70403/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,8,9⟩)) [18,70,20,21,47],⟨139,true,(107689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,8,9⟩)) [36,71,37,20,63],⟨389,true,(4873/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [32,71,34,55,33,20,45],⟨789,true,(95613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [25,26,73],⟨189,true,(281613/1000000)⟩⟩]

def recordsRootpmmmmpm : Array Endpoint := recordsThrough seedsRootpmmmmpm stepsRootpmmmmpm 27

theorem recordsRootpmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmpm) : RecordsHold A recordsRootpmmmmpm := by
  have hsigns := signsRootpmmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmmmpm_sound S hp) records_empty seedsRootpmmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmmmpm stepsRootpmmmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmmmpm stepsRootpmmmmpm 27) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmmmpm.drop 24).take 3) (by decide +kernel)
  exact h1

def factorsRootpmmmmpm : List PhysicalFactor := [
   ⟨.quadArea (3,1,0,2) true (.original (.contact 0)) [5,6,7] 1 15 8 0,[((-2413071/62500000),[]),((-93/91),[0]),(1,[0,0]),((93/91),[0,1])]⟩,
   ⟨.quadArea (1,2,8,3) true (.original (.scalar 45)) [6,7] 56 15 20 29,[((-32271/500000),[]),((-88937/1000000),[0,1]),((88937/1000000),[0,10]),((-808063/1000000),[1,2]),((897/1000),[1,11]),((808063/1000000),[2,10]),((-808063/1000000),[11])]⟩,
   ⟨.quadArea (2,3,9,1) true (.original (.contact 0)) [6,7] 30 15 69 71,[((-7664333819/250000000000),[]),((-801689/1000000),[0]),(1,[0,1,2]),((-1),[0,1,13]),((-1),[0,2,12]),((801689/1000000),[0,12]),(1,[0,13]),((-801689/1000000),[1,2]),((801689/1000000),[1,13])]⟩,
   ⟨.quadArea (8,3,9,1) true (.original (.scalar 46)) [6,7] 72 20 74 71,[((-30326622357/1000000000000),[]),((-801689/1000000),[0]),((801689/1000000),[0,12]),((-2502011/299000000),[2,10]),((-237203/299000),[2,12]),((2502011/299000000),[10,13]),((2502011/299000000),[11]),((-2502011/299000000),[11,12]),((237203/299000),[13])]⟩,
   ⟨.endpoint (1,3,6) false 51,[((210661/500000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,3) false 41,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (0,1,7) false 48,[((627579/1000000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 49,[((441579/1000000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,7) true 59,[((-63521/500000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 29,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 28,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,8) false 32,[((-93/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,7,9) false 33,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,8) false 31,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,9) true 37,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 35,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 61,[((-129197/1000000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,8) true 38,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,3) true 15,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,9) true 69,[((-71171/250000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 17,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,8) false 20,[((-347/500),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,9) true 71,[((-107689/1000000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) false 19,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 21,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 25,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,6,7) false 23,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 24,[((-279/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,4) true 9,[((-93/250),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,8) true 12,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 10,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-93/250),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 5,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 7,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 4,[((-347/500),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 13,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,6) false 53,[((-7289/62500),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 14,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,7,8) false 39,[((-93/1000),[]),((-1),[4,9]),(1,[4,11]),(1,[5,8]),((-1),[5,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,3,1) [5,6,7] false) true,[((-93/91),[]),(1,[0]),(1,[1,2])]⟩,
   ⟨.relation (.quad (0,2,4,1) [5,7] false) true,[((-93/125),[]),(1,[0,3]),(1,[1])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5,7] false) true,[((-93/125),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.quadSupport (2,4,1,0) false (.original (.contact 1)) [5,7] (.standard 1),[((53103/62500),[0,1]),((-53103/62500),[1]),(1,[1,1])]⟩,
   ⟨.quadSupport (7,1,0,2) false (.original (.scalar 48)) [5] (.opposite [] [5] (149/20)),[((65271/1000000),[0,1]),((-65271/1000000),[0,8]),((627579/1000000),[1,9])]⟩,
   ⟨.quadSupport (0,8,6,1) true (.original (.scalar 43)) [5,7] (.opposite [5,7] [7] (199/10)),[((18507/10000),[0,6]),((-18507/10000),[0,10]),((-897/1000),[6,11]),((897/1000),[7,10])]⟩,
   ⟨.quadSupport (7,1,0,8) false (.original (.scalar 48)) [5] (.opposite [] [5] (149/20)),[((-65271/1000000),[0,8]),((65271/1000000),[0,10]),((-627579/1000000),[8,11]),((627579/1000000),[9,10])]⟩,
   ⟨.quadSupport (1,2,8,3) true (.original (.scalar 45)) [6,7] (.opposite [6,7] [] (139/10)),[((3957/10000),[0,1]),((-3957/10000),[0,10]),((-12927/10000),[1,2]),((897/1000),[1,11]),((12927/10000),[2,10]),((-12927/10000),[11])]⟩,
   ⟨.quadSupport (2,3,9,1) true (.original (.contact 0)) [6,7] (.standard 1),[((-53103/62500),[0]),(1,[0,1,2]),((-1),[0,1,13]),((-1),[0,2,12]),((53103/62500),[0,12]),(1,[0,13]),((-53103/62500),[1,2]),((53103/62500),[1,13])]⟩]

def polynomialsRootpmmmmpm : List Polynomial := factorsRootpmmmmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmpm) : ∀ p ∈ polynomialsRootpmmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmmmpm_sound S hp) (signsRootpmmmmpm_sound S hp) (recordsRootpmmmmpm_sound S hp)
  decide +kernel

def midRootpmmmmpm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmmmmpm : Box := [((12527/15625),(43667/50000)),((121631/200000),(43667/50000)),((77857/100000),(43667/50000)),((121631/200000),(43667/50000)),((1331/12500),(136957/250000)),((219919/1000000),(304617/500000)),((794641/1000000),(86563/100000)),((372817/1000000),(702387/1000000)),((319459/1000000),(604447/1000000)),((188047/500000),(351407/500000)),((768831/1000000),1),((1331/12500),(8967/50000)),((139103/1000000),(6317/15625)),((469897/500000),1)]

def cutsRootpmmmmpm : List Cut := [
   ⟨30,11,true,(105749/1000000)⟩,
   ⟨34,12,true,(10571/100000)⟩,
   ⟨19,2,true,(433439/1000000)⟩,
   ⟨22,2,true,(95379/125000)⟩,
   ⟨22,11,false,(1161/6250)⟩,
   ⟨31,5,true,(105749/1000000)⟩,
   ⟨35,4,true,(10571/100000)⟩,
   ⟨36,0,true,(12527/15625)⟩,
   ⟨36,6,true,(788851/1000000)⟩,
   ⟨17,8,false,(170489/200000)⟩,
   ⟨33,8,true,(317131/1000000)⟩,
   ⟨6,8,false,(782783/1000000)⟩,
   ⟨13,8,false,(176047/250000)⟩,
   ⟨24,7,false,(19669/25000)⟩,
   ⟨4,7,true,(346909/1000000)⟩,
   ⟨37,5,true,(33297/200000)⟩,
   ⟨27,9,false,(738253/1000000)⟩,
   ⟨40,9,true,(28729/125000)⟩,
   ⟨38,5,true,(177091/1000000)⟩,
   ⟨52,13,true,(401237/500000)⟩,
   ⟨2,13,true,(409227/500000)⟩,
   ⟨3,13,true,(164459/200000)⟩,
   ⟨30,1,true,(100129/200000)⟩,
   ⟨20,12,true,(137597/1000000)⟩,
   ⟨23,13,true,(222317/250000)⟩,
   ⟨25,0,false,(874637/1000000)⟩,
   ⟨25,3,true,(606649/1000000)⟩,
   ⟨25,12,false,(102597/250000)⟩,
   ⟨25,13,true,(469249/500000)⟩,
   ⟨35,4,true,(106329/1000000)⟩,
   ⟨7,4,false,(110157/200000)⟩,
   ⟨16,7,false,(353937/500000)⟩,
   ⟨36,6,true,(12398/15625)⟩,
   ⟨33,8,true,(318989/1000000)⟩,
   ⟨39,9,true,(235273/1000000)⟩,
   ⟨13,8,false,(169021/250000)⟩,
   ⟨26,9,true,(250937/1000000)⟩,
   ⟨27,9,false,(176437/250000)⟩,
   ⟨38,5,true,(177339/1000000)⟩,
   ⟨43,2,false,(874637/1000000)⟩,
   ⟨41,1,true,(606649/1000000)⟩,
   ⟨42,1,false,(874637/1000000)⟩,
   ⟨51,10,true,(140793/200000)⟩,
   ⟨1,10,true,(362243/500000)⟩,
   ⟨8,3,false,(874637/1000000)⟩,
   ⟨30,11,true,(106329/1000000)⟩,
   ⟨10,10,true,(380399/500000)⟩,
   ⟨20,12,true,(27757/200000)⟩,
   ⟨22,2,true,(155393/200000)⟩,
   ⟨22,11,false,(180637/1000000)⟩,
   ⟨25,0,false,(54601/62500)⟩,
   ⟨25,3,true,(607837/1000000)⟩,
   ⟨25,12,false,(81117/200000)⟩,
   ⟨25,13,true,(939519/1000000)⟩,
   ⟨35,4,true,(53227/500000)⟩,
   ⟨14,10,true,(76609/100000)⟩,
   ⟨16,7,false,(87939/125000)⟩,
   ⟨36,6,true,(794399/1000000)⟩,
   ⟨33,8,true,(159681/500000)⟩,
   ⟨13,8,false,(132787/200000)⟩,
   ⟨4,7,true,(35897/100000)⟩,
   ⟨37,5,true,(45077/250000)⟩,
   ⟨26,9,true,(320453/1000000)⟩,
   ⟨27,9,false,(703423/1000000)⟩,
   ⟨28,7,true,(18541/50000)⟩,
   ⟨43,2,false,(54601/62500)⟩,
   ⟨41,1,true,(607837/1000000)⟩,
   ⟨42,1,false,(54601/62500)⟩,
   ⟨8,3,false,(54601/62500)⟩,
   ⟨30,11,true,(53227/500000)⟩,
   ⟨20,12,true,(139037/1000000)⟩,
   ⟨22,2,true,(155623/200000)⟩,
   ⟨22,11,false,(5613/31250)⟩,
   ⟨25,0,false,(873397/1000000)⟩,
   ⟨25,3,true,(608089/1000000)⟩,
   ⟨25,12,false,(101141/250000)⟩,
   ⟨25,13,true,(939737/1000000)⟩,
   ⟨35,4,true,(1331/12500)⟩,
   ⟨14,10,true,(768261/1000000)⟩,
   ⟨16,7,false,(35131/50000)⟩,
   ⟨36,6,true,(397299/500000)⟩,
   ⟨33,8,true,(159721/500000)⟩,
   ⟨13,8,false,(630307/1000000)⟩,
   ⟨37,5,true,(100841/500000)⟩,
   ⟨26,9,true,(176177/500000)⟩,
   ⟨27,9,false,(35147/50000)⟩,
   ⟨28,7,true,(372409/1000000)⟩,
   ⟨43,2,false,(873397/1000000)⟩,
   ⟨41,1,true,(608089/1000000)⟩,
   ⟨42,1,false,(873397/1000000)⟩,
   ⟨8,3,false,(873397/1000000)⟩,
   ⟨30,11,true,(1331/12500)⟩,
   ⟨20,12,true,(139091/1000000)⟩,
   ⟨22,2,true,(155697/200000)⟩,
   ⟨22,11,false,(179397/1000000)⟩,
   ⟨25,0,false,(17467/20000)⟩,
   ⟨25,3,true,(608143/1000000)⟩,
   ⟨25,12,false,(80869/200000)⟩,
   ⟨25,13,true,(117473/125000)⟩,
   ⟨14,10,true,(153743/200000)⟩,
   ⟨16,7,false,(175607/250000)⟩,
   ⟨36,6,true,(794641/1000000)⟩,
   ⟨33,8,true,(319459/1000000)⟩,
   ⟨13,8,false,(4921/8000)⟩,
   ⟨37,5,true,(106091/500000)⟩,
   ⟨26,9,true,(91593/250000)⟩,
   ⟨27,9,false,(175709/250000)⟩,
   ⟨28,7,true,(18637/50000)⟩,
   ⟨43,2,false,(17467/20000)⟩,
   ⟨41,1,true,(608143/1000000)⟩,
   ⟨42,1,false,(17467/20000)⟩,
   ⟨8,3,false,(17467/20000)⟩,
   ⟨20,12,true,(139103/1000000)⟩,
   ⟨22,2,true,(155711/200000)⟩,
   ⟨22,11,false,(3587/20000)⟩,
   ⟨25,0,false,(43667/50000)⟩,
   ⟨25,3,true,(121631/200000)⟩,
   ⟨25,12,false,(202149/500000)⟩,
   ⟨25,13,true,(469897/500000)⟩,
   ⟨14,10,true,(768811/1000000)⟩,
   ⟨16,7,false,(702387/1000000)⟩,
   ⟨13,8,false,(608503/1000000)⟩,
   ⟨37,5,true,(13559/62500)⟩,
   ⟨26,9,true,(74483/200000)⟩,
   ⟨27,9,false,(351407/500000)⟩,
   ⟨28,7,true,(93201/250000)⟩,
   ⟨43,2,false,(43667/50000)⟩,
   ⟨41,1,true,(121631/200000)⟩,
   ⟨42,1,false,(43667/50000)⟩,
   ⟨8,3,false,(43667/50000)⟩,
   ⟨22,2,true,(77857/100000)⟩,
   ⟨22,11,false,(8967/50000)⟩,
   ⟨25,12,false,(6317/15625)⟩,
   ⟨21,4,false,(549909/1000000)⟩,
   ⟨14,10,true,(768831/1000000)⟩,
   ⟨13,8,false,(302829/500000)⟩,
   ⟨37,5,true,(8761/40000)⟩,
   ⟨26,9,true,(187499/500000)⟩,
   ⟨28,7,true,(372817/1000000)⟩,
   ⟨21,4,false,(136957/250000)⟩,
   ⟨13,8,false,(604447/1000000)⟩,
   ⟨37,5,true,(219919/1000000)⟩,
   ⟨26,9,true,(188047/500000)⟩]

theorem midRootpmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmpm) : midRootpmmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmpm) : boxRootpmmmmpm.Holds x := by
  have hb := midRootpmmmmpm_sound S hp
  have hf := factorsRootpmmmmpm_sound S hp
  have b0 : Box.Holds [((12527/15625),(874637/1000000)),((100129/200000),(879439/1000000)),((95379/125000),(879759/1000000)),((606649/1000000),(10993/12500)),((106329/1000000),(110157/200000)),((177091/1000000),(304617/500000)),((788851/1000000),(86563/100000)),((346909/1000000),(353937/500000)),((317131/1000000),(176047/250000)),((28729/125000),(738253/1000000)),((171363/250000),1),((105749/1000000),(1161/6250)),((137597/1000000),(102597/250000)),((469249/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmmmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((12527/15625),(54601/62500)),((606649/1000000),(874637/1000000)),((155393/200000),(874637/1000000)),((607837/1000000),(874637/1000000)),((53227/500000),(110157/200000)),((45077/250000),(304617/500000)),((794399/1000000),(86563/100000)),((35897/100000),(87939/125000)),((159681/500000),(132787/200000)),((320453/1000000),(703423/1000000)),((76609/100000),1),((106329/1000000),(180637/1000000)),((27757/200000),(81117/200000)),((939519/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmmmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((12527/15625),(17467/20000)),((608089/1000000),(873397/1000000)),((155697/200000),(873397/1000000)),((608089/1000000),(873397/1000000)),((1331/12500),(110157/200000)),((100841/500000),(304617/500000)),((397299/500000),(86563/100000)),((372409/1000000),(35131/50000)),((159721/500000),(630307/1000000)),((176177/500000),(35147/50000)),((768261/1000000),1),((1331/12500),(179397/1000000)),((139091/1000000),(101141/250000)),((939737/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmmmpm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((12527/15625),(43667/50000)),((121631/200000),(17467/20000)),((155711/200000),(43667/50000)),((121631/200000),(17467/20000)),((1331/12500),(110157/200000)),((13559/62500),(304617/500000)),((794641/1000000),(86563/100000)),((93201/250000),(702387/1000000)),((319459/1000000),(608503/1000000)),((74483/200000),(351407/500000)),((768811/1000000),1),((1331/12500),(3587/20000)),((139103/1000000),(202149/500000)),((469897/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmmmpm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((12527/15625),(43667/50000)),((121631/200000),(43667/50000)),((77857/100000),(43667/50000)),((121631/200000),(43667/50000)),((1331/12500),(136957/250000)),((219919/1000000),(304617/500000)),((794641/1000000),(86563/100000)),((372817/1000000),(702387/1000000)),((319459/1000000),(604447/1000000)),((188047/500000),(351407/500000)),((768831/1000000),1),((1331/12500),(8967/50000)),((139103/1000000),(6317/15625)),((469897/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpmmmmpm.drop 128).take 15) (by decide +kernel)
  exact b4

def combinationRootpmmmmpm : Combination := ⟨[.coordinate 0 true,.coordinate 13 false,.coordinate 1 false,.coordinate 2 false,.coordinate 11 false,.coordinate 12 false,.coordinate 2 true,.coordinate 9 false,.physical 43,.coordinate 3 true,.coordinate 6 false,.coordinate 6 true,.physical 42,.coordinate 8 true,.coordinate 10 true,.coordinate 10 false,.physical 5,.physical 41,.coordinate 1 true,.coordinate 9 true,.coordinate 12 true,.coordinate 3 false,.coordinate 7 false,.coordinate 0 false,.coordinate 8 false,.physical 29,.coordinate 7 true,.coordinate 11 true,.physical 32,.physical 30,.coordinate 13 true,.physical 10,.physical 22,.physical 15,.physical 25,.physical 14,.physical 18,.physical 16,.physical 36,.physical 11,.physical 12,.physical 9,.physical 13,.physical 26,.physical 27,.physical 28,.physical 44,.physical 0,.physical 45,.physical 47,.physical 46,.physical 48,.physical 49,.physical 50],
   [(16,[0,1]),
    (108,[0,0,2]),
    (92,[0,0,3]),
    (18,[0,0,4]),
    (1000,[0,0,5]),
    (12,[0,6,7]),
    (92,[0,6,8]),
    (163,[0,9,10]),
    (540,[0,1,9]),
    (187,[0,11,12]),
    (70,[0,10,13]),
    (139,[0,1,13]),
    (71,[0,10,14]),
    (253,[0,1,2]),
    (18,[0,7,10]),
    (33,[0,1,15]),
    (161,[0,12,15]),
    (27,[0,1,16]),
    (26,[0,8,17]),
    (82,[0,12,17]),
    (76,[7,12,18]),
    (92,[6,6,12]),
    (102,[6,9,10]),
    (224,[6,11,12]),
    (147,[6,10,13]),
    (12,[6,12,19]),
    (31,[6,10,20]),
    (1,[6,7,20]),
    (9,[6,15,20]),
    (45,[6,12,21]),
    (28,[6,8,10]),
    (58,[6,12,15]),
    (255,[9,9,22]),
    (125,[9,13,22]),
    (74,[9,20,22]),
    (390,[9,12,23]),
    (21,[3,9,12]),
    (52,[1,9,24]),
    (391,[1,9,25]),
    (192,[8,9,17]),
    (2,[8,11,11]),
    (2,[11,15,26]),
    (8,[8,11,13]),
    (28,[3,11,27]),
    (11,[8,11,27]),
    (58,[11,17,27]),
    (87,[8,11,23]),
    (11,[3,8,11]),
    (87,[1,11,24]),
    (82,[7,11,12]),
    (1,[8,11,15]),
    (36,[4,11,12]),
    (27,[1,11,17]),
    (142,[12,23,26]),
    (39,[3,15,26]),
    (15,[17,21,26]),
    (81,[17,24,26]),
    (25,[5,17,26]),
    (36,[17,17,26]),
    (180,[13,14,22]),
    (160,[13,23,27]),
    (2,[5,13,27]),
    (18,[13,17,27]),
    (91,[13,20,22]),
    (65,[13,22,23]),
    (143,[13,15,23]),
    (91,[2,8,13]),
    (55,[8,13,21]),
    (2,[1,13,15]),
    (70,[12,14,19]),
    (98,[10,12,19]),
    (18,[15,17,19]),
    (15,[4,12,19]),
    (10,[8,10,14]),
    (13,[7,8,14]),
    (9,[5,8,14]),
    (53,[8,8,14]),
    (58,[8,14,17]),
    (15,[7,23,27]),
    (96,[2,8,27]),
    (59,[2,17,27]),
    (1,[5,7,27]),
    (49,[3,17,20]),
    (3,[7,10,20]),
    (70,[8,12,20]),
    (41,[17,21,23]),
    (18,[4,12,23]),
    (317,[5,12,23]),
    (61,[1,2,10]),
    (13,[1,2,4]),
    (36,[1,3,24]),
    (45,[1,3,17]),
    (18,[3,12,25]),
    (7,[1,15,21]),
    (232,[8,21,25]),
    (20,[7,10,17]),
    (43,[5,8,10]),
    (86,[12,22,24]),
    (95,[12,15,22]),
    (111,[12,17,22]),
    (89,[1,24,25]),
    (36,[1,7,15]),
    (103,[7,12,15]),
    (89,[5,7,12]),
    (12,[1,15,28]),
    (2,[1,12,15]),
    (4,[5,8,25]),
    (58,[1,8,25]),
    (82,[8,17,25]),
    (137,[13,29]),
    (14,[29,30]),
    (4,[3,29]),
    (48,[21,29]),
    (2,[7,29]),
    (7,[25,29]),
    (109,[28,29]),
    (13,[16,29]),
    (79,[22,31]),
    (13,[7,31]),
    (46,[0,32]),
    (69,[10,32]),
    (26,[0,33]),
    (447,[0,34]),
    (45,[6,34]),
    (7,[14,34]),
    (27,[10,34]),
    (52,[24,34]),
    (391,[25,34]),
    (166,[28,34]),
    (2,[11,35]),
    (37,[13,35]),
    (13,[3,35]),
    (11,[21,35]),
    (64,[25,35]),
    (6,[28,35]),
    (64,[0,36]),
    (53,[8,36]),
    (204,[9,37]),
    (64,[13,37]),
    (58,[14,37]),
    (49,[20,37]),
    (151,[23,37]),
    (290,[25,37]),
    (40,[28,37]),
    (203,[9,38]),
    (11,[19,38]),
    (13,[14,38]),
    (2,[10,38]),
    (81,[24,38]),
    (71,[4,38]),
    (107,[5,38]),
    (78,[25,38]),
    (43,[0,39]),
    (92,[6,39]),
    (102,[9,39]),
    (2,[10,39]),
    (91,[24,39]),
    (79,[4,39]),
    (25,[5,39]),
    (65,[25,39]),
    (12,[12,40]),
    (36,[1,41]),
    (1,[6,42]),
    (87,[11,42]),
    (2,[14,42]),
    (147,[23,42]),
    (1,[4,42]),
    (89,[25,42]),
    (59,[28,42]),
    (143,[11,43]),
    (45,[30,43]),
    (18,[21,43]),
    (2,[5,43]),
    (204,[25,43]),
    (31,[28,43]),
    (203,[16,43]),
    (143,[14,44]),
    (91,[20,44]),
    (151,[23,44]),
    (20,[21,44]),
    (113,[25,44]),
    (47,[17,45]),
    (67,[1,46]),
    (27,[1,47]),
    (98,[1,48]),
    (89,[1,49]),
    (19,[12,50]),
    (58,[1,51]),
    (18,[12,52]),
    (15,[1,53])]⟩

theorem terminalRootpmmmmpm_checked : combinationRootpmmmmpm.check polynomialsRootpmmmmpm boxRootpmmmmpm = true := by decide +kernel

theorem caseRootpmmmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmmmpm) : False :=
  Combination.false_of_check (boxRootpmmmmpm_sound S hp) (factorsRootpmmmmpm_sound S hp) terminalRootpmmmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
