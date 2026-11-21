module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootmppmmpm

/-! Exact signed and affine deductions for rootmppmmpmp. -/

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

def pathRootmppmmpmp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (3,5,6) true]

def inputRootmppmmpmp : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((93/250),(879759/1000000)),((8257/15625),(10993/12500)),((10571/100000),(33283/62500)),((153897/1000000),(599997/1000000)),((317131/1000000),(723949/1000000)),((37733/200000),(330747/500000)),((103657/500000),(741487/1000000)),((505413/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmp) : inputRootmppmmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootmppmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmp) (by decide +kernel) hp))) (boxRootmppmmpm_sound S (scope_sound (earlier := pathRootmppmmpm) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootmppmmpmp : List SignStep := [
   .box (0,6,9) true (18133624467/500000000000),
   .box (1,4,5) false (163441133/12500000000),
   .box (2,3,5) true (-4311313839/62500000000),
   .box (2,4,5) true (51/12500),
   .box (3,5,9) false (-6429587499/500000000000),
   .box (4,5,8) true (3612292323/500000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(0,1,6),[5],7,Bracket.fact (1,6,7) true⟩ false (7961267153/12500000000) .box,
   .capacity ⟨(1,2,9),[6],7,Bracket.fact (2,9,7) false⟩ true (5120228143/7812500000) .box,
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false)]

def tableRootmppmmpmp : List SFact := conclusions (initial ++ pathRootmppmmpmp) traceRootmppmmpmp

theorem signsRootmppmmpmp_checked :
    replaySigns inputRootmppmmpmp (initial ++ pathRootmppmmpmp) traceRootmppmmpmp = some tableRootmppmmpmp := by decide +kernel

theorem signsRootmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmp) : AllHold (SFact.Holds V) tableRootmppmmpmp :=
  S.stage_signs hp (inputRootmppmmpmp_sound S hp) signsRootmppmmpmp_checked

def seedsRootmppmmpmp : List (Seed × ℚ) := [
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [6],(279/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,9) true [7],(279/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(5120228143/7812500000)),
   (.cap (1,4,8) false .box,(10541130107/12500000000)),
   (.cap (2,4,5) true .box,(773729599997/1000000000000))]

def ancestorsRootmppmmpmp : Array Endpoint := #[
   ]

theorem seedsRootmppmmpmp_checked :
    (seedsRootmppmmpmp.all (fun (b,v) => b.check inputRootmppmmpmp tableRootmppmmpmp ancestorsRootmppmmpmp v)) = true := by decide +kernel

def stepsRootmppmmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [24,12,2],⟨146,false,(2167/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [13,2,15,1,25],⟨246,true,(138069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,7⟩)) [29,8,19,1,28],⟨247,true,(13949/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [29,24,2],⟨146,false,(648371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [30,16,21],⟨249,true,(37199/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [5],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [1],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [10,4,11,1,33],⟨248,true,(136169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [32,2,15,1,25],⟨246,true,(140707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [35,5,17,1,26],⟨234,true,(121587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,7⟩)) [36,8,19,1,31],⟨247,true,(119727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [38,16,21],⟨249,true,(305727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [37],⟨124,false,(878413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [40,36,2],⟨146,false,(322353/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [37,4,11,1,33],⟨248,true,(68283/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [39,2,15,1,25],⟨246,true,(141861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [42,5,17,1,26],⟨234,true,(60859/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,7⟩)) [43,8,19,1,41],⟨247,true,(60287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [45,16,21],⟨249,true,(153287/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [44],⟨124,false,(439141/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [47,43,2],⟨146,false,(643421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [44,4,11,1,33],⟨248,true,(136617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [46,2,15,1,25],⟨246,true,(141981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [49,5,17,1,26],⟨234,true,(24347/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,7⟩)) [50,8,19,1,48],⟨247,true,(1888/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 3 4)) [51,9,5,14,1,18,33],⟨456,true,(141207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [52,16,21],⟨249,true,(19177/62500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [51],⟨124,false,(175653/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [55,50,2],⟨146,false,(160821/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [51,4,11,1,33],⟨248,true,(8539/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [54,2,15,1,25],⟨246,true,(71009/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [57,5,17,1,26],⟨234,true,(121737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,7⟩)) [58,8,19,1,56],⟨247,true,(120863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [60,16,21],⟨249,true,(306863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [59],⟨124,false,(878263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [62,2,7],⟨246,false,(506263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [62,58,2],⟨146,false,(128649/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [62,3,8],⟨247,false,(506263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [61,2,15,1,25],⟨246,true,(71011/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,7⟩)) [66,8,19,1,64],⟨247,true,(120871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,4,9⟩)) [15,7,20,2,63],⟨169,true,(12813/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [15,2,68],⟨129,true,(36063/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [67,16,21],⟨249,true,(306871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [70,2,15,1,25],⟨246,true,(17753/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [71,62,2],⟨146,false,(643239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [71,14,53],⟨245,true,(376231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [27,71,14],⟨456,false,(269353/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,7⟩)) [71,8,19,1,72],⟨247,true,(120873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [75,16,21],⟨249,true,(306873/1000000)⟩⟩]

def recordsRootmppmmpmp : Array Endpoint := recordsThrough seedsRootmppmmpmp stepsRootmppmmpmp 49

theorem recordsRootmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmp) : RecordsHold A recordsRootmppmmpmp := by
  have hsigns := signsRootmppmmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmpmp_sound S hp) records_empty seedsRootmppmmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmmpmp stepsRootmppmmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmppmmpmp stepsRootmppmmpmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootmppmmpmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootmppmmpmp stepsRootmppmmpmp 49) :=
    S.run_area hsigns h1 (ss := (stepsRootmppmmpmp.drop 48).take 1) (by decide +kernel)
  exact h2

def factorsRootmppmmpmp : List PhysicalFactor := [
   ⟨.endpoint (2,4,5) true 73,[((-376231/1000000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,6,9) false 15,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (4,6,7) false 19,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 20,[((-279/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,4) true 1,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,3,7) true 6,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,5,6) false 0,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 22,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,7,9) true 23,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩]

def polynomialsRootmppmmpmp : List Polynomial := factorsRootmppmmpmp.map PhysicalFactor.polynomial

theorem factorsRootmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmp) : ∀ p ∈ polynomialsRootmppmmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmmpmp_sound S hp) (signsRootmppmmpmp_sound S hp) (recordsRootmppmmpmp_sound S hp)
  decide +kernel

def midRootmppmmpmp : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((93/250),(879759/1000000)),((8257/15625),(10993/12500)),((10571/100000),(33283/62500)),((153897/1000000),(599997/1000000)),((317131/1000000),(723949/1000000)),((37733/200000),(330747/500000)),((103657/500000),(741487/1000000)),((505413/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootmppmmpmp : Box := [((26433/50000),(10997/12500)),((26433/50000),(879439/1000000)),((93/250),(879759/1000000)),((26433/50000),(10993/12500)),((10571/100000),(503209/1000000)),((1279/8000),(599997/1000000)),((317131/1000000),(14129/20000)),((37733/200000),(63941/100000)),((112219/500000),(735521/1000000)),((253213/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootmppmmpmp : List Cut := [
   ⟨4,3,true,(264263/500000)⟩,
   ⟨3,7,false,(63941/100000)⟩,
   ⟨1,6,false,(14129/20000)⟩,
   ⟨7,8,true,(69/320)⟩,
   ⟨2,8,false,(735521/1000000)⟩,
   ⟨5,9,true,(506377/1000000)⟩,
   ⟨6,5,true,(1279/8000)⟩,
   ⟨0,4,false,(503209/1000000)⟩,
   ⟨8,8,true,(112219/500000)⟩,
   ⟨9,1,true,(264263/500000)⟩,
   ⟨10,0,true,(264263/500000)⟩,
   ⟨4,3,true,(264289/500000)⟩,
   ⟨5,9,true,(506397/1000000)⟩,
   ⟨9,1,true,(264289/500000)⟩,
   ⟨10,0,true,(264289/500000)⟩,
   ⟨4,3,true,(132153/250000)⟩,
   ⟨5,9,true,(506411/1000000)⟩,
   ⟨9,1,true,(132153/250000)⟩,
   ⟨10,0,true,(132153/250000)⟩,
   ⟨4,3,true,(105727/200000)⟩,
   ⟨9,1,true,(105727/200000)⟩,
   ⟨10,0,true,(105727/200000)⟩,
   ⟨4,3,true,(10573/20000)⟩,
   ⟨5,9,true,(253213/500000)⟩,
   ⟨9,1,true,(10573/20000)⟩,
   ⟨10,0,true,(10573/20000)⟩,
   ⟨4,3,true,(26433/50000)⟩,
   ⟨9,1,true,(26433/50000)⟩,
   ⟨10,0,true,(26433/50000)⟩]

theorem midRootmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmp) : midRootmppmmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmp) : boxRootmppmmpmp.Holds x := by
  have hb := midRootmppmmpmp_sound S hp
  have hf := factorsRootmppmmpmp_sound S hp
  have b0 : Box.Holds [((26433/50000),(10997/12500)),((26433/50000),(879439/1000000)),((93/250),(879759/1000000)),((26433/50000),(10993/12500)),((10571/100000),(503209/1000000)),((1279/8000),(599997/1000000)),((317131/1000000),(14129/20000)),((37733/200000),(63941/100000)),((112219/500000),(735521/1000000)),((253213/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmmpmp.drop 0).take 29) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
