module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmpmpmm. -/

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

def pathRootpmpmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) false,Bracket.fact (0,3,5) false]

def inputRootpmpmpmm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpmm) : inputRootpmpmpmm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmpmpmm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 3 4 true ⟨(0,2,6),[],4,Bracket.fact (6,0,4) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,5,9),[],3,Bracket.fact (5,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (6,8,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨4,6,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(1,3,4),[6],7,Bracket.fact (1,3,7) false⟩ true (157/250) .box,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmpmpmm : List SFact := conclusions (initial ++ pathRootpmpmpmm) traceRootpmpmpmm

theorem signsRootpmpmpmm_checked :
    replaySigns inputRootpmpmpmm (initial ++ pathRootpmpmpmm) traceRootpmpmpmm = some tableRootpmpmpmm := by decide +kernel

theorem signsRootpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpmm) : AllHold (SFact.Holds V) tableRootpmpmpmm :=
  S.stage_signs hp (inputRootpmpmpmm_sound S hp) signsRootpmpmpmm_checked

def seedsRootpmpmpmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(93/250)),
   (.floor (0,1,4) false,(8649/62500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [7],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5],(279/1000)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(93/250)),
   (.floor (1,2,4) true,(93/250)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,8) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [7],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (2,8,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [6],(279/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (4,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,6) false .box,(813579/1000000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,3,4) true .box,(53851/62500)),
   (.cap (0,8,9) true .box,(88440/89401)),
   (.cap (1,3,4) true .box,(157/250)),
   (.cap (2,3,4) true .box,(157/250)),
   (.cap (2,4,8) false .box,(157/250))]

def ancestorsRootpmpmpmm : Array Endpoint := #[
   ]

theorem seedsRootpmpmpmm_checked :
    (seedsRootpmpmpmm.all (fun (b,v) => b.check inputRootpmpmpmm tableRootpmpmpmm ancestorsRootpmpmpmm v)) = true := by decide +kernel

def stepsRootpmpmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,6⟩)) [33,22,41,16,54],⟨236,true,(48203/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,6⟩)) [35,21,41,17,55],⟨146,true,(48203/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [41,22,58],⟨134,true,(141203/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [57,35,41],⟨234,true,(141203/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,7] false)) [50],⟨29,true,(81/250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,6⟩)) [60,22,41,16,54],⟨236,true,(9691/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,6⟩)) [35,59,41,17,55],⟨146,true,(9691/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [41,22,63],⟨134,true,(28291/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [62,35,41],⟨234,true,(28291/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,6⟩)) [65,22,41,16,54],⟨236,true,(19397/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,6⟩)) [35,64,41,17,55],⟨146,true,(19397/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [41,22,67],⟨134,true,(56597/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [66,35,41],⟨234,true,(56597/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,6⟩)) [69,22,41,16,54],⟨236,true,(24249/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,6⟩)) [35,68,41,17,55],⟨146,true,(24249/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [41,22,71],⟨134,true,(70749/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [70,35,41],⟨234,true,(70749/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [73],⟨124,false,(179251/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,6⟩)) [73,22,41,16,54],⟨236,true,(96997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,6⟩)) [35,72,41,17,55],⟨146,true,(96997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [0,41,7,22,2,75,74],⟨36,true,(103159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 2 3 4)) [6,45,73,15,7,44,52],⟨267,true,(25203/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 1 2 4)) [0,47,7,32,2,40,74],⟨89,true,(198889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [41,52,77],⟨46,false,(665457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [78,19,29],⟨126,true,(71703/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [41,22,76],⟨134,true,(282997/1000000)⟩⟩]

def recordsRootpmpmpmm : Array Endpoint := recordsThrough seedsRootpmpmpmm stepsRootpmpmpmm 26

theorem recordsRootpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpmm) : RecordsHold A recordsRootpmpmpmm := by
  have hsigns := signsRootpmpmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmpmm_sound S hp) records_empty seedsRootpmpmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpmpmm stepsRootpmpmpmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmpmpmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmpmpmm stepsRootpmpmpmm 26) :=
    S.run_area hsigns h0 (ss := (stepsRootpmpmpmm.drop 24).take 2) (by decide +kernel)
  exact h1

def factorsRootpmpmpmm : List PhysicalFactor := [
   ⟨.quadArea (8,9,0,2) false (.original (.scalar 53)) [5] 79 40 11 61,[((-18496677/1000000000),[]),((88440/89401),[1,11]),((-48298951/89401000),[1,13]),((48298951/89401000),[10,13]),((-48298951/89401000),[11,12])]⟩,
   ⟨.quadArea (2,3,6,1) true (.original (.contact 0)) [7] 75 16 81 22,[((-6668379/250000000),[]),((-93/200),[0]),(1,[0,1,2]),((-1),[0,1,7]),((-1),[0,2,6]),((93/200),[0,6]),(1,[0,7]),((-93/200),[1,2]),((93/200),[1,7])]⟩,
   ⟨.quadArea (4,1,7,3) true (.original (.contact 2)) [6] 25 82 42 23,[((-25947/1000000),[]),((449/1000),[0]),((-1),[0,2,3]),(1,[0,2,8]),((551/1000),[0,3]),((-1),[0,8]),(1,[2,3,9]),((-551/1000),[2,8]),((-551/1000),[3,9]),((551/1000),[8]),((-449/1000),[9])]⟩,
   ⟨.endpoint (0,2,4) true 51,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,3,4) true 52,[((-8649/62500),[]),(1,[2,3])]⟩,
   ⟨.endpoint (0,4,6) false 80,[((665457/1000000),[]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (0,1,3) false 48,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (0,1,9) false 50,[((21/50),[]),((-1),[0,12])]⟩,
   ⟨.endpoint (2,3,8) false 34,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) false 35,[((-93/1000),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (2,7,9) false 39,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 37,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,8) false 38,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (3,4,6) true 41,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,6) false 43,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,7) true 44,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (4,6,7) false 45,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 46,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,4) true 17,[((-93/250),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,5) false 18,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 23,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 24,[((-279/1000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) true 22,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,9) true 27,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 30,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 31,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) false 29,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,4) true 7,[((-93/250),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 10,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 11,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 8,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 9,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 12,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-93/250),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 4,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 14,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,6) true 13,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 15,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (0,2,8,6) [5] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.relation (.quad (1,5,2,6) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,6]),((-1),[1,5]),(1,[1,7])]⟩,
   ⟨.relation (.quad (1,5,2,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[1,5]),(1,[1,13])]⟩,
   ⟨.relation (.quad (1,7,3,4) [6] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[2,3]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [6] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,4) [6] false) true,[((551/1000),[]),((-1),[1]),(1,[1,11]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,7) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,13]),((-1),[8,13]),((-1),[9]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.quadSupport (6,1,0,5) false (.original (.scalar 49)) [7] (.standard 0),[((-274179/1000000),[0,4]),((274179/1000000),[0,6]),((813579/1000000),[4,7]),((-813579/1000000),[5,6])]⟩,
   ⟨.quadSupport (2,3,6,1) true (.original (.contact 0)) [7] (.opposite [7] [] (149/20)),[((-13857/20000),[0]),(1,[0,1,2]),((-1),[0,1,7]),((-1),[0,2,6]),((13857/20000),[0,6]),(1,[0,7]),((-13857/20000),[1,2]),((13857/20000),[1,7])]⟩,
   ⟨.quadSupport (2,8,4,1) false (.original (.scalar 56)) [7] (.opposite [7] [7] 12),[((-157/250),[0,1]),((279/250),[0,3]),((-61/125),[0,10]),((279/250),[1]),((-61/125),[1,11])]⟩]

def polynomialsRootpmpmpmm : List Polynomial := factorsRootpmpmpmm.map PhysicalFactor.polynomial

theorem factorsRootpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpmm) : ∀ p ∈ polynomialsRootpmpmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmpmpmm_sound S hp) (signsRootpmpmpmm_sound S hp) (recordsRootpmpmpmm_sound S hp)
  decide +kernel

def midRootpmpmpmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmpmpmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((93/250),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((117747/250000),(86563/100000)),((28147/50000),(864527/1000000)),((174723/1000000),(672629/1000000)),((317247/1000000),(389599/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootpmpmpmm : List Cut := [
   ⟨29,11,true,(105749/1000000)⟩,
   ⟨34,12,true,(10571/100000)⟩,
   ⟨21,11,false,(15019/25000)⟩,
   ⟨30,5,true,(105749/1000000)⟩,
   ⟨35,4,true,(10571/100000)⟩,
   ⟨31,7,true,(317247/1000000)⟩,
   ⟨36,6,true,(317131/1000000)⟩,
   ⟨28,9,true,(317247/1000000)⟩,
   ⟨10,8,false,(672629/1000000)⟩,
   ⟨22,7,true,(485251/1000000)⟩,
   ⟨37,4,true,(128809/1000000)⟩,
   ⟨9,6,true,(117747/250000)⟩,
   ⟨32,4,true,(225913/1000000)⟩,
   ⟨32,5,false,(454067/1000000)⟩,
   ⟨20,9,false,(19669/25000)⟩,
   ⟨43,2,true,(461749/1000000)⟩,
   ⟨53,7,true,(485891/1000000)⟩,
   ⟨1,7,true,(125003/250000)⟩,
   ⟨2,9,false,(389599/500000)⟩,
   ⟨48,11,false,(19209/40000)⟩,
   ⟨22,7,true,(28147/50000)⟩]

theorem midRootpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpmm) : midRootpmpmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmpmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmpmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpmm) : boxRootpmpmpmm.Holds x := by
  have hb := midRootpmpmpmm_sound S hp
  have hf := factorsRootpmpmpmm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((93/250),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((117747/250000),(86563/100000)),((28147/50000),(864527/1000000)),((174723/1000000),(672629/1000000)),((317247/1000000),(389599/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmpmpmm.drop 0).take 21) (by decide +kernel)
  exact b0

def combinationRootpmpmpmm : Combination := ⟨[.coordinate 2 true,.physical 41,.coordinate 3 true,.coordinate 13 false,.coordinate 11 true,.coordinate 12 true,.coordinate 6 false,.coordinate 8 false,.coordinate 12 false,.coordinate 0 true,.coordinate 10 false,.coordinate 7 true,.physical 40,.coordinate 1 true,.coordinate 11 false,.coordinate 4 true,.coordinate 5 true,.coordinate 9 true,.coordinate 9 false,.coordinate 13 true,.coordinate 4 false,.coordinate 5 false,.coordinate 7 false,.coordinate 8 true,.coordinate 10 true,.coordinate 0 false,.coordinate 1 false,.physical 6,.physical 42,.coordinate 2 false,.coordinate 6 true,.physical 27,.coordinate 3 false,.physical 33,.physical 3,.physical 29,.physical 4,.physical 7,.physical 8,.physical 18,.physical 23,.physical 30,.physical 12,.physical 19,.physical 13,.physical 17,.physical 25,.physical 39,.physical 10,.physical 22,.physical 24,.physical 9,.physical 32,.physical 5,.physical 11,.physical 14,.physical 20,.physical 38,.physical 26,.physical 15,.physical 16,.physical 52,.physical 43,.physical 44,.physical 0,.physical 54,.physical 45,.physical 46,.physical 47,.physical 49,.physical 50,.physical 51],
   [(86,[0,1]),
    (9,[2,3]),
    (181,[1,4]),
    (5,[3,5]),
    (38,[1,6]),
    (15,[1,7]),
    (132,[1,8]),
    (44,[0,9,10]),
    (295,[9,11,12]),
    (1,[3,13,13]),
    (197,[3,13,14]),
    (33,[0,1,15]),
    (22,[0,10,16]),
    (270,[0,10,11]),
    (30,[0,10,17]),
    (604,[0,5,18]),
    (132,[0,1,19]),
    (14,[0,10,20]),
    (128,[0,1,21]),
    (38,[0,1,6]),
    (260,[0,1,22]),
    (137,[0,3,7]),
    (37,[0,1,7]),
    (26,[0,1,18]),
    (170,[0,10,10]),
    (16,[0,1,10]),
    (14,[2,2,3]),
    (7,[2,3,23]),
    (296,[2,3,17]),
    (3,[2,3,24]),
    (49,[2,3,4]),
    (14,[2,3,5]),
    (7,[2,25,26]),
    (3,[2,3,20]),
    (2,[2,3,27]),
    (4,[11,12,15]),
    (127,[1,11,15]),
    (202,[4,15,25]),
    (42,[4,6,15]),
    (44,[4,15,22]),
    (462,[4,15,18]),
    (59,[4,10,15]),
    (3,[15,25,28]),
    (36,[15,28,29]),
    (411,[6,15,28]),
    (235,[15,22,28]),
    (185,[7,15,28]),
    (6,[10,15,28]),
    (127,[8,15,28]),
    (3,[12,15,28]),
    (89,[16,28,30]),
    (373,[11,12,16]),
    (187,[3,16,24]),
    (108,[4,16,26]),
    (4,[4,10,16]),
    (187,[5,16,18]),
    (24,[5,10,16]),
    (399,[10,16,25]),
    (160,[10,16,26]),
    (70,[12,16,26]),
    (42,[6,10,16]),
    (129,[1,6,16]),
    (44,[10,16,22]),
    (162,[3,7,16]),
    (442,[1,7,16]),
    (20,[10,16,18]),
    (59,[10,10,16]),
    (566,[1,8,16]),
    (43,[1,12,16]),
    (63,[3,25,30]),
    (25,[3,30,31]),
    (165,[28,28,30]),
    (119,[1,11,24]),
    (42,[5,11,25]),
    (51,[5,11,26]),
    (143,[10,11,25]),
    (229,[1,11,29]),
    (4,[10,11,32]),
    (195,[1,11,21]),
    (210,[1,11,33]),
    (791,[23,24,28]),
    (168,[4,23,26]),
    (151,[4,10,23]),
    (272,[3,4,23]),
    (25,[3,21,23]),
    (205,[3,23,28]),
    (15,[4,10,17]),
    (51,[1,17,32]),
    (151,[10,10,17]),
    (2,[1,8,17]),
    (98,[3,24,25]),
    (342,[1,24,25]),
    (270,[22,24,28]),
    (82,[3,7,24]),
    (96,[24,28,28]),
    (16,[12,24,28]),
    (4,[4,4,26]),
    (280,[4,5,25]),
    (25,[4,5,26]),
    (82,[4,5,7]),
    (15,[4,10,25]),
    (69,[4,26,26]),
    (74,[4,26,29]),
    (11,[4,22,26]),
    (229,[4,10,26]),
    (169,[3,4,26]),
    (192,[3,4,20]),
    (36,[1,4,20]),
    (24,[1,4,6]),
    (54,[1,4,34]),
    (15,[5,5,25]),
    (2,[5,5,18]),
    (129,[5,25,26]),
    (2,[3,5,7]),
    (2,[3,5,31]),
    (4,[1,10,19]),
    (108,[10,25,26]),
    (132,[3,25,29]),
    (58,[1,25,32]),
    (5,[3,20,25]),
    (3,[1,20,25]),
    (13,[1,18,25]),
    (151,[10,10,25]),
    (19,[3,20,29]),
    (69,[22,28,29]),
    (186,[12,28,29]),
    (186,[6,28,32]),
    (7,[28,28,32]),
    (4,[3,10,21]),
    (35,[6,8,28]),
    (122,[1,6,33]),
    (210,[22,28,28]),
    (282,[12,22,28]),
    (422,[3,7,14]),
    (62,[1,7,27]),
    (82,[7,28,28]),
    (152,[3,10,18]),
    (247,[1,10,18]),
    (13,[18,28,28]),
    (105,[12,18,28]),
    (10,[1,8,27]),
    (251,[15,35]),
    (413,[23,35]),
    (113,[26,35]),
    (153,[18,35]),
    (210,[3,36]),
    (60,[1,37]),
    (186,[0,38]),
    (10,[30,38]),
    (287,[20,38]),
    (46,[3,39]),
    (131,[11,40]),
    (55,[17,40]),
    (3,[20,40]),
    (387,[6,40]),
    (82,[10,40]),
    (51,[1,40]),
    (79,[0,41]),
    (459,[6,41]),
    (475,[22,41]),
    (670,[7,41]),
    (275,[18,41]),
    (225,[10,41]),
    (169,[14,41]),
    (672,[8,41]),
    (112,[12,41]),
    (453,[42]),
    (22,[0,42]),
    (6,[23,42]),
    (4,[4,42]),
    (24,[5,42]),
    (192,[19,42]),
    (42,[6,42]),
    (44,[22,42]),
    (462,[18,42]),
    (59,[10,42]),
    (43,[33,42]),
    (186,[0,43]),
    (328,[6,43]),
    (233,[7,43]),
    (281,[14,43]),
    (129,[8,43]),
    (1000,[44]),
    (81,[2,44]),
    (88,[15,44]),
    (89,[16,44]),
    (57,[24,44]),
    (33,[4,44]),
    (262,[19,44]),
    (1,[29,44]),
    (452,[7,44]),
    (105,[18,44]),
    (14,[8,44]),
    (383,[28,44]),
    (58,[9,45]),
    (65,[2,45]),
    (241,[17,45]),
    (477,[7,45]),
    (232,[4,46]),
    (15,[5,46]),
    (452,[0,47]),
    (132,[10,47]),
    (75,[8,47]),
    (21,[3,47]),
    (17,[12,47]),
    (132,[0,48]),
    (51,[2,48]),
    (187,[16,48]),
    (25,[30,48]),
    (2,[5,48]),
    (118,[25,48]),
    (346,[22,48]),
    (3,[10,48]),
    (615,[14,48]),
    (172,[0,49]),
    (40,[15,49]),
    (2,[4,49]),
    (359,[32,49]),
    (44,[18,49]),
    (6,[8,49]),
    (215,[12,49]),
    (815,[50]),
    (30,[0,50]),
    (66,[2,50]),
    (442,[16,50]),
    (15,[4,50]),
    (152,[19,50]),
    (247,[25,50]),
    (6,[20,50]),
    (151,[10,50]),
    (82,[8,50]),
    (250,[31,50]),
    (17,[2,51]),
    (83,[15,51]),
    (25,[23,51]),
    (127,[24,51]),
    (33,[4,51]),
    (51,[5,51]),
    (498,[19,51]),
    (574,[29,51]),
    (284,[21,51]),
    (346,[18,51]),
    (197,[28,51]),
    (145,[52]),
    (85,[2,52]),
    (267,[24,52]),
    (22,[4,52]),
    (19,[19,52]),
    (65,[26,52]),
    (36,[29,52]),
    (415,[6,52]),
    (235,[22,52]),
    (228,[7,52]),
    (127,[8,52]),
    (17,[1,53]),
    (6,[10,54]),
    (186,[1,55]),
    (396,[2,56]),
    (640,[24,56]),
    (29,[5,56]),
    (222,[25,56]),
    (37,[26,56]),
    (44,[22,56]),
    (330,[7,56]),
    (145,[1,57]),
    (43,[15,58]),
    (30,[4,58]),
    (358,[5,58]),
    (44,[25,58]),
    (8,[26,58]),
    (438,[59]),
    (17,[2,59]),
    (43,[15,59]),
    (67,[24,59]),
    (30,[4,59]),
    (262,[19,59]),
    (390,[29,59]),
    (44,[8,59]),
    (66,[10,60]),
    (3,[1,61]),
    (44,[10,62]),
    (8,[1,63]),
    (2,[1,64]),
    (116,[3,65]),
    (5,[3,66]),
    (147,[22,67]),
    (330,[23,68]),
    (484,[23,69]),
    (49,[4,69]),
    (125,[10,70]),
    (281,[28,70]),
    (472,[0,71]),
    (452,[30,71]),
    (105,[11,71]),
    (84,[24,71]),
    (14,[5,71]),
    (51,[32,71]),
    (66,[33,71])]⟩

theorem terminalRootpmpmpmm_checked : combinationRootpmpmpmm.check polynomialsRootpmpmpmm boxRootpmpmpmm = true := by decide +kernel

theorem caseRootpmpmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmpmpmm) : False :=
  Combination.false_of_check (boxRootpmpmpmm_sound S hp) (factorsRootpmpmpmm_sound S hp) terminalRootpmpmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
