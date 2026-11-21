module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppmppm. -/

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

def pathRootmppmppm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (3,5,6) true,Bracket.fact (0,5,9) false]

def inputRootmppmppm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppm) : inputRootmppmppm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppmppm : List SignStep := [
   .extreme 4 9 true ⟨(0,2,5),[],9,Bracket.fact (2,5,9) false⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (3,5,0) true⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],0,Bracket.fact (4,5,0) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .extreme 0 2 true ⟨(5,8,9),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,1,9),[5],6,Bracket.fact (9,0,6) true⟩ false (21/50) .sideBase,
   .capacity ⟨(0,1,9),[5],7,Bracket.fact (9,0,7) true⟩ false (21/50) .sideBase,
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,7,9⟩ (Bracket.fact (0,5,7) false),
   .plucker ⟨5,0,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,4,5,9⟩ (Bracket.fact (7,4,5) true)]

def tableRootmppmppm : List SFact := conclusions (initial ++ pathRootmppmppm) traceRootmppmppm

theorem signsRootmppmppm_checked :
    replaySigns inputRootmppmppm (initial ++ pathRootmppmppm) traceRootmppmppm = some tableRootmppmppm := by decide +kernel

theorem signsRootmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppm) : AllHold (SFact.Holds V) tableRootmppmppm :=
  S.stage_signs hp (inputRootmppmppm_sound S hp) signsRootmppmppm_checked

def seedsRootmppmppm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(93/250)),
   (.cost (0,1,4) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,9) false [5],(279/1000)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,7) true [6],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,6) false [],(93/1000)),
   (.cost (0,4,9) true [],(93/1000)),
   (.cost (0,5,9) false [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,5,9) false [6],(279/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,4) false .box,(804609/1000000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (1,2,4) true .box,(897/1000))]

def ancestorsRootmppmppm : Array Endpoint := #[
   ]

theorem seedsRootmppmppm_checked :
    (seedsRootmppmppm.all (fun (b,v) => b.check inputRootmppmppm tableRootmppmppm ancestorsRootmppmppm v)) = true := by decide +kernel

def stepsRootmppmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,9) 5)) [29,2,11],⟨159,false,(117/500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,9) 5)) [29,18,11],⟨15,false,(117/500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [30,22,13],⟨146,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,2,9⟩)) [23,2,12,11,31],⟨25,true,(73923/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6] false)) [29],⟨29,true,(81/250)⟩⟩]

def recordsRootmppmppm : Array Endpoint := recordsThrough seedsRootmppmppm stepsRootmppmppm 5

theorem recordsRootmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppm) : RecordsHold A recordsRootmppmppm := by
  have hsigns := signsRootmppmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmppm_sound S hp) records_empty seedsRootmppmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmppm stepsRootmppmppm 5) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmppm.drop 0).take 5) (by decide +kernel)
  exact h0

def factorsRootmppmppm : List PhysicalFactor := [
   ⟨.quadArea (9,1,5,2) false (.original (.scalar 31)) [6] 18 14 23 12,[((-25947/1000000),[]),((43/200),[0,1]),((-43/200),[0,12]),((-449/1000),[1,5]),((117/500),[1,13]),((-449/1000),[4,13]),((449/1000),[5,12])]⟩,
   ⟨.endpoint (0,1,5) false 32,[((117/500),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 21,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,6,9) false 24,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,5,6) true 25,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (4,7,9) false 26,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 12,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 16,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,5,6) true 17,[((-93/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,8) true 19,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (1,6,9) true 20,[((-93/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,4) true 6,[((-93/250),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 7,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 35,[((-81/250),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 34,[((-73923/500000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,6) false 9,[((-93/1000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,3) false 0,[((-93/250),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 4,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-279/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 3,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,9) false 11,[((-93/1000),[]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (6,7,9) true 27,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,4,1) [5,6] false) true,[((-93/125),[]),(1,[0,3]),(1,[1])]⟩,
   ⟨.relation (.quad (0,2,4,5) [6] false) true,[((-449/1000),[]),(1,[1]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.relation (.quad (0,2,9,5) [6] false) true,[((-449/1000),[]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.spread (0,2,9,1) 5 6 2 1 true (1457/250),[((-135501/250000),[]),((-1),[0,4]),(1,[0,6]),(1,[0,12]),((-1),[1,5]),(1,[1,7]),(1,[1,13])]⟩,
   ⟨.quadSupport (6,4,1,0) false (.original (.scalar 33)) [5] (.opposite [5] [5] 12),[((279/250),[0,6]),((81/200),[3,7]),((-81/200),[6])]⟩,
   ⟨.quadSupport (0,4,9,1) true (.original (.scalar 28)) [5] (.opposite [5] [] (149/20)),[((-13857/20000),[0,3]),((13857/20000),[0,12]),((804609/1000000),[3,13]),((-804609/1000000),[12])]⟩]

def polynomialsRootmppmppm : List Polynomial := factorsRootmppmppm.map PhysicalFactor.polynomial

theorem factorsRootmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppm) : ∀ p ∈ polynomialsRootmppmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmppm_sound S hp) (signsRootmppmppm_sound S hp) (recordsRootmppmppm_sound S hp)
  decide +kernel

def midRootmppmppm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppmppm : Box := [((588933/1000000),(779971/1000000)),((1171/2000),(779971/1000000)),((93/250),(779971/1000000)),((1171/2000),(779971/1000000)),((23847/200000),(42397/200000)),((191737/500000),(108567/200000)),((71541/200000),(64543/100000)),((87097/500000),(290769/500000)),((118137/250000),(54073/62500)),((44463/125000),(50007/62500)),((76033/100000),1),((14821/125000),(281999/500000)),((73567/200000),(65087/125000)),((223663/250000),1)]

def cutsRootmppmppm : List Cut := [
   ⟨14,11,true,(105749/1000000)⟩,
   ⟨20,0,true,(535821/1000000)⟩,
   ⟨20,12,true,(317131/1000000)⟩,
   ⟨8,0,false,(834611/1000000)⟩,
   ⟨8,3,true,(129371/250000)⟩,
   ⟨8,13,true,(161791/200000)⟩,
   ⟨16,5,true,(168113/1000000)⟩,
   ⟨21,4,true,(111429/1000000)⟩,
   ⟨1,4,false,(218357/500000)⟩,
   ⟨22,6,true,(334287/1000000)⟩,
   ⟨13,9,true,(317247/1000000)⟩,
   ⟨19,8,true,(334287/1000000)⟩,
   ⟨4,6,false,(723949/1000000)⟩,
   ⟨10,7,false,(336393/500000)⟩,
   ⟨23,4,false,(13859/50000)⟩,
   ⟨23,5,true,(351723/1000000)⟩,
   ⟨24,8,true,(415959/1000000)⟩,
   ⟨27,2,false,(834611/1000000)⟩,
   ⟨25,1,true,(129371/250000)⟩,
   ⟨26,1,false,(834611/1000000)⟩,
   ⟨2,3,false,(834611/1000000)⟩,
   ⟨14,11,true,(111429/1000000)⟩,
   ⟨20,12,true,(334287/1000000)⟩,
   ⟨3,10,true,(693333/1000000)⟩,
   ⟨8,0,false,(814121/1000000)⟩,
   ⟨8,3,true,(6683/12500)⟩,
   ⟨8,13,true,(833167/1000000)⟩,
   ⟨21,4,true,(114233/1000000)⟩,
   ⟨7,0,true,(107319/200000)⟩,
   ⟨7,5,false,(18477/31250)⟩,
   ⟨22,6,true,(3427/10000)⟩,
   ⟨13,9,true,(334287/1000000)⟩,
   ⟨6,9,false,(82431/100000)⟩,
   ⟨4,6,false,(686929/1000000)⟩,
   ⟨10,7,false,(328793/500000)⟩,
   ⟨5,7,false,(80451/125000)⟩,
   ⟨23,4,false,(51579/200000)⟩,
   ⟨23,5,true,(361391/1000000)⟩,
   ⟨24,8,true,(224347/500000)⟩,
   ⟨27,2,false,(814121/1000000)⟩,
   ⟨25,1,true,(6683/12500)⟩,
   ⟨26,1,false,(814121/1000000)⟩,
   ⟨2,3,false,(814121/1000000)⟩,
   ⟨14,11,true,(114233/1000000)⟩,
   ⟨20,12,true,(3427/10000)⟩,
   ⟨3,10,true,(71417/100000)⟩,
   ⟨3,11,false,(153569/250000)⟩,
   ⟨8,0,false,(32109/40000)⟩,
   ⟨8,3,true,(135847/250000)⟩,
   ⟨8,13,true,(105737/125000)⟩,
   ⟨21,4,true,(23171/200000)⟩,
   ⟨7,0,true,(554539/1000000)⟩,
   ⟨7,5,false,(574259/1000000)⟩,
   ⟨22,6,true,(173783/500000)⟩,
   ⟨13,9,true,(3427/10000)⟩,
   ⟨6,9,false,(819411/1000000)⟩,
   ⟨4,6,false,(670009/1000000)⟩,
   ⟨5,7,false,(619411/1000000)⟩,
   ⟨23,4,false,(121773/500000)⟩,
   ⟨23,5,true,(366819/1000000)⟩,
   ⟨24,8,true,(456381/1000000)⟩,
   ⟨27,2,false,(32109/40000)⟩,
   ⟨25,1,true,(135847/250000)⟩,
   ⟨26,1,false,(32109/40000)⟩,
   ⟨2,3,false,(32109/40000)⟩,
   ⟨14,11,true,(23171/200000)⟩,
   ⟨20,12,true,(173783/500000)⟩,
   ⟨3,10,true,(90643/125000)⟩,
   ⟨3,11,false,(599051/1000000)⟩,
   ⟨8,0,false,(198919/250000)⟩,
   ⟨8,3,true,(278169/500000)⟩,
   ⟨8,13,true,(863271/1000000)⟩,
   ⟨21,4,true,(116881/1000000)⟩,
   ⟨7,0,true,(564931/1000000)⟩,
   ⟨7,5,false,(563967/1000000)⟩,
   ⟨22,6,true,(70129/200000)⟩,
   ⟨13,9,true,(173783/500000)⟩,
   ⟨6,9,false,(407217/500000)⟩,
   ⟨4,6,false,(330299/500000)⟩,
   ⟨5,7,false,(605657/1000000)⟩,
   ⟨23,4,false,(232437/1000000)⟩,
   ⟨23,5,true,(186193/500000)⟩,
   ⟨24,8,true,(3687/8000)⟩,
   ⟨27,2,false,(198919/250000)⟩,
   ⟨25,1,true,(278169/500000)⟩,
   ⟨26,1,false,(198919/250000)⟩,
   ⟨2,3,false,(198919/250000)⟩,
   ⟨14,11,true,(116881/1000000)⟩,
   ⟨20,12,true,(70129/200000)⟩,
   ⟨3,10,true,(738391/1000000)⟩,
   ⟨3,11,false,(586057/1000000)⟩,
   ⟨8,0,false,(395513/500000)⟩,
   ⟨8,3,true,(141101/250000)⟩,
   ⟨8,13,true,(436771/500000)⟩,
   ⟨21,4,true,(1837/15625)⟩,
   ⟨7,0,true,(114819/200000)⟩,
   ⟨7,5,false,(34829/62500)⟩,
   ⟨22,6,true,(176353/500000)⟩,
   ⟨13,9,true,(70129/200000)⟩,
   ⟨6,9,false,(810773/1000000)⟩,
   ⟨4,6,false,(654777/1000000)⟩,
   ⟨5,7,false,(119403/200000)⟩,
   ⟨23,4,false,(56427/250000)⟩,
   ⟨23,5,true,(93961/250000)⟩,
   ⟨23,12,true,(351181/1000000)⟩,
   ⟨24,8,true,(464147/1000000)⟩,
   ⟨27,2,false,(395513/500000)⟩,
   ⟨25,1,true,(141101/250000)⟩,
   ⟨26,1,false,(395513/500000)⟩,
   ⟨2,3,false,(395513/500000)⟩,
   ⟨14,11,true,(1837/15625)⟩,
   ⟨20,12,true,(176353/500000)⟩,
   ⟨3,10,true,(373357/500000)⟩,
   ⟨3,11,false,(288763/500000)⟩,
   ⟨8,0,false,(787827/1000000)⟩,
   ⟨8,3,true,(71383/125000)⟩,
   ⟨8,13,true,(27549/31250)⟩,
   ⟨21,4,true,(59023/500000)⟩,
   ⟨7,0,true,(579961/1000000)⟩,
   ⟨7,5,false,(55269/100000)⟩,
   ⟨22,6,true,(177069/500000)⟩,
   ⟨13,9,true,(176353/500000)⟩,
   ⟨6,9,false,(40393/50000)⟩,
   ⟨4,6,false,(650937/1000000)⟩,
   ⟨5,7,false,(591249/1000000)⟩,
   ⟨23,4,false,(27619/125000)⟩,
   ⟨23,5,true,(75693/200000)⟩,
   ⟨23,12,true,(356557/1000000)⟩,
   ⟨24,8,true,(233639/500000)⟩,
   ⟨27,2,false,(787827/1000000)⟩,
   ⟨25,1,true,(71383/125000)⟩,
   ⟨26,1,false,(787827/1000000)⟩,
   ⟨2,3,false,(787827/1000000)⟩,
   ⟨14,11,true,(59023/500000)⟩,
   ⟨3,10,true,(37669/50000)⟩,
   ⟨3,11,false,(142753/250000)⟩,
   ⟨8,0,false,(392179/500000)⟩,
   ⟨8,3,true,(115593/200000)⟩,
   ⟨8,13,true,(888109/1000000)⟩,
   ⟨21,4,true,(14821/125000)⟩,
   ⟨7,0,true,(292237/500000)⟩,
   ⟨7,5,false,(274133/500000)⟩,
   ⟨22,6,true,(44463/125000)⟩,
   ⟨13,9,true,(177069/500000)⟩,
   ⟨6,9,false,(100553/125000)⟩,
   ⟨4,6,false,(129659/200000)⟩,
   ⟨5,7,false,(586729/1000000)⟩,
   ⟨23,4,false,(216731/1000000)⟩,
   ⟨23,5,true,(190419/500000)⟩,
   ⟨23,12,true,(45211/125000)⟩,
   ⟨24,8,true,(3757/8000)⟩,
   ⟨27,2,false,(392179/500000)⟩,
   ⟨25,1,true,(115593/200000)⟩,
   ⟨26,1,false,(392179/500000)⟩,
   ⟨2,3,false,(392179/500000)⟩,
   ⟨14,11,true,(14821/125000)⟩,
   ⟨3,10,true,(76033/100000)⟩,
   ⟨3,11,false,(281999/500000)⟩,
   ⟨8,0,false,(779971/1000000)⟩,
   ⟨8,3,true,(1171/2000)⟩,
   ⟨8,13,true,(223663/250000)⟩,
   ⟨21,4,true,(23847/200000)⟩,
   ⟨7,0,true,(588933/1000000)⟩,
   ⟨7,5,false,(108567/200000)⟩,
   ⟨22,6,true,(71541/200000)⟩,
   ⟨13,9,true,(44463/125000)⟩,
   ⟨6,9,false,(50007/62500)⟩,
   ⟨4,6,false,(64543/100000)⟩,
   ⟨5,7,false,(290769/500000)⟩,
   ⟨23,4,false,(42397/200000)⟩,
   ⟨23,5,true,(191737/500000)⟩,
   ⟨23,12,true,(73567/200000)⟩,
   ⟨24,8,true,(118137/250000)⟩,
   ⟨27,2,false,(779971/1000000)⟩,
   ⟨25,1,true,(1171/2000)⟩,
   ⟨26,1,false,(779971/1000000)⟩,
   ⟨2,3,false,(779971/1000000)⟩]

theorem midRootmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppm) : midRootmppmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppm) : boxRootmppmppm.Holds x := by
  have hb := midRootmppmppm_sound S hp
  have hf := factorsRootmppmppm_sound S hp
  have b0 : Box.Holds [((107319/200000),(814121/1000000)),((129371/250000),(834611/1000000)),((93/250),(834611/1000000)),((6683/12500),(834611/1000000)),((114233/1000000),(13859/50000)),((351723/1000000),(18477/31250)),((3427/10000),(723949/1000000)),((87097/500000),(336393/500000)),((415959/1000000),(54073/62500)),((334287/1000000),(432719/500000)),((693333/1000000),1),((111429/1000000),(157181/250000)),((334287/1000000),(65087/125000)),((833167/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((554539/1000000),(32109/40000)),((135847/250000),(32109/40000)),((93/250),(32109/40000)),((135847/250000),(814121/1000000)),((23171/200000),(121773/500000)),((366819/1000000),(574259/1000000)),((173783/500000),(670009/1000000)),((87097/500000),(619411/1000000)),((456381/1000000),(54073/62500)),((3427/10000),(819411/1000000)),((71417/100000),1),((114233/1000000),(153569/250000)),((3427/10000),(65087/125000)),((105737/125000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmppm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((114819/200000),(395513/500000)),((278169/500000),(198919/250000)),((93/250),(198919/250000)),((141101/250000),(198919/250000)),((1837/15625),(232437/1000000)),((186193/500000),(563967/1000000)),((70129/200000),(330299/500000)),((87097/500000),(605657/1000000)),((3687/8000),(54073/62500)),((173783/500000),(407217/500000)),((738391/1000000),1),((116881/1000000),(586057/1000000)),((70129/200000),(65087/125000)),((436771/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootmppmppm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((579961/1000000),(787827/1000000)),((141101/250000),(395513/500000)),((93/250),(395513/500000)),((71383/125000),(395513/500000)),((59023/500000),(27619/125000)),((75693/200000),(55269/100000)),((177069/500000),(650937/1000000)),((87097/500000),(591249/1000000)),((464147/1000000),(54073/62500)),((176353/500000),(40393/50000)),((373357/500000),1),((1837/15625),(288763/500000)),((356557/1000000),(65087/125000)),((27549/31250),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootmppmppm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((292237/500000),(779971/1000000)),((115593/200000),(392179/500000)),((93/250),(392179/500000)),((1171/2000),(392179/500000)),((14821/125000),(216731/1000000)),((190419/500000),(274133/500000)),((44463/125000),(129659/200000)),((87097/500000),(586729/1000000)),((3757/8000),(54073/62500)),((177069/500000),(100553/125000)),((76033/100000),1),((14821/125000),(281999/500000)),((45211/125000),(65087/125000)),((888109/1000000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootmppmppm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((588933/1000000),(779971/1000000)),((1171/2000),(779971/1000000)),((93/250),(779971/1000000)),((1171/2000),(779971/1000000)),((23847/200000),(42397/200000)),((191737/500000),(108567/200000)),((71541/200000),(64543/100000)),((87097/500000),(290769/500000)),((118137/250000),(54073/62500)),((44463/125000),(50007/62500)),((76033/100000),1),((14821/125000),(281999/500000)),((73567/200000),(65087/125000)),((223663/250000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootmppmppm.drop 160).take 17) (by decide +kernel)
  exact b5

def combinationRootmppmppm : Combination := ⟨[.coordinate 13 false,.physical 12,.coordinate 0 true,.coordinate 0 false,.coordinate 3 false,.coordinate 1 true,.coordinate 1 false,.coordinate 5 false,.coordinate 7 false,.coordinate 3 true,.coordinate 12 true,.coordinate 4 true,.coordinate 13 true,.physical 18,.coordinate 5 true,.coordinate 6 true,.coordinate 7 true,.physical 25,.physical 26,.coordinate 6 false,.coordinate 12 false,.coordinate 4 false,.physical 15,.physical 8,.physical 16,.physical 21,.physical 7,.physical 11,.physical 4,.physical 23,.physical 9,.physical 17,.physical 28,.physical 31,.physical 32,.physical 33,.physical 29,.physical 30,.physical 0],
   [(11,[0,1]),
    (2,[2,3,4]),
    (6,[5,6,7]),
    (1,[5,6,8]),
    (2,[0,9,9]),
    (8,[3,9,10]),
    (1,[8,11,12]),
    (1,[3,8,11]),
    (35,[1,3,11]),
    (1,[6,11,13]),
    (15,[1,8,11]),
    (1,[3,4,14]),
    (1,[7,10,15]),
    (7,[6,7,15]),
    (1,[4,6,16]),
    (1,[7,10,12]),
    (75,[1,3,10]),
    (12,[3,10,13]),
    (6,[6,10,13]),
    (1,[7,8,10]),
    (36,[1,7,10]),
    (1,[7,10,13]),
    (1,[1,8,10]),
    (6,[12,12,17]),
    (74,[1,12,17]),
    (80,[1,12,18]),
    (6,[3,6,19]),
    (89,[1,3,4]),
    (4,[3,4,13]),
    (6,[0,3,20]),
    (7,[0,4,6]),
    (3,[6,13,17]),
    (1,[4,4,13]),
    (1,[0,4,19]),
    (4,[0,4,13]),
    (4,[4,13,17]),
    (36,[0,1,21]),
    (1,[0,1,19]),
    (2,[13,17,19]),
    (12,[13,17,20]),
    (80,[0,1,13]),
    (4,[0,22]),
    (2,[9,23]),
    (1,[14,23]),
    (1,[15,23]),
    (6,[12,23]),
    (100,[1,23]),
    (3,[0,24]),
    (2,[12,25]),
    (8,[19,25]),
    (2,[20,25]),
    (57,[1,25]),
    (3,[9,26]),
    (8,[19,26]),
    (3,[1,26]),
    (3,[17,27]),
    (2,[4,28]),
    (1,[7,28]),
    (4,[1,28]),
    (4,[12,29]),
    (37,[1,29]),
    (1,[12,30]),
    (1,[20,30]),
    (15,[1,30]),
    (1,[10,31]),
    (13,[0,32]),
    (4,[17,32]),
    (7,[18,32]),
    (3,[17,33]),
    (1,[0,34]),
    (18,[18,35]),
    (1,[0,36]),
    (1,[18,37]),
    (6,[0,38])]⟩

theorem terminalRootmppmppm_checked : combinationRootmppmppm.check polynomialsRootmppmppm boxRootmppmppm = true := by decide +kernel

theorem caseRootmppmppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmppm) : False :=
  Combination.false_of_check (boxRootmppmppm_sound S hp) (factorsRootmppmppm_sound S hp) terminalRootmppmppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
