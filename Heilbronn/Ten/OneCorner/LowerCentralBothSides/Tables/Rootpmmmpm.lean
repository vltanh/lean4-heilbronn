module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmmmpm. -/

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

def pathRootpmmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) false,Bracket.fact (1,7,8) true,Bracket.fact (6,7,8) false]

def inputRootpmmmpm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpm) : inputRootpmmmpm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmmmpm : List SignStep := [
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,2,3,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,6,9) true),
   .plucker ⟨8,1,2,6,7⟩ (Bracket.fact (8,1,6) true),
   .plucker ⟨8,1,2,6,9⟩ (Bracket.fact (8,6,9) false),
   .plucker ⟨8,1,3,4,6⟩ (Bracket.fact (8,4,6) true)]

def tableRootpmmmpm : List SFact := conclusions (initial ++ pathRootpmmmpm) traceRootpmmmpm

theorem signsRootpmmmpm_checked :
    replaySigns inputRootpmmmpm (initial ++ pathRootpmmmpm) traceRootpmmmpm = some tableRootpmmmpm := by decide +kernel

theorem signsRootpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpm) : AllHold (SFact.Holds V) tableRootpmmmpm :=
  S.stage_signs hp (inputRootpmmmpm_sound S hp) signsRootpmmmpm_checked

def seedsRootpmmmpm : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,4) true [7],(279/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [6,7],(347/500)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,4) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,8) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (3,8,9) false [],(93/1000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cap (0,1,8) false .box,(897/1000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,2,8) true .box,(897/1000)),
   (.cap (2,3,8) false .box,(37240871/74750000)),
   (.cap (2,3,9) true .box,(217171/250000)),
   (.cap (2,4,8) false .box,(157/250))]

def ancestorsRootpmmmpm : Array Endpoint := #[
   ]

theorem seedsRootpmmmpm_checked :
    (seedsRootpmmmpm.all (fun (b,v) => b.check inputRootpmmmpm tableRootpmmmpm ancestorsRootpmmmpm v)) = true := by decide +kernel

def stepsRootpmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [33,17,10],⟨137,false,(21/40)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [34,10,16],⟨278,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [11,32,30],⟨12,false,(623/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,8))) [35,33,11],⟨138,false,(350603/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,8,1) [5,6,7] false)) [30],⟨28,true,(62489/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,8,1) [5,6,7] false)) [32],⟨18,true,(300989/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,6,9,1) [5,7] false)) [31],⟨69,true,(81/250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [40,9,4],⟨15,false,(437/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [18,13,23,7,41],⟨234,true,(52189/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [46],⟨124,false,(447811/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [7,15,12,13,47],⟨139,true,(50517/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [46,11,18,8,33],⟨248,true,(54841/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 1 2 4 8)) [8,28,49,48,11,24,36],⟨148,true,(29231/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,3,4⟩)) [18,50,23,11,37],⟨138,true,(120089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 8)) [20,51,29,7,21,14,39],⟨136,true,(14831/125000)⟩⟩]

def recordsRootpmmmpm : Array Endpoint := recordsThrough seedsRootpmmmpm stepsRootpmmmpm 15

theorem recordsRootpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpm) : RecordsHold A recordsRootpmmmpm := by
  have hsigns := signsRootpmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmmpm_sound S hp) records_empty seedsRootpmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmmpm stepsRootpmmmpm 15) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmmpm.drop 0).take 15) (by decide +kernel)
  exact h0

def factorsRootpmmmpm : List PhysicalFactor := [
   ⟨.quadArea (3,1,2,8) false (.original (.scalar 33)) [6,7] 7 51 18 11,[((-32271/500000),[]),((82911/1000000),[0]),((-82911/1000000),[0,10]),((-814089/1000000),[1,2]),((814089/1000000),[1,11]),((897/1000),[2,10]),((-897/1000),[11])]⟩,
   ⟨.endpoint (1,3,7) false 38,[((21/40),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,1,5) false 45,[((437/1000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 18,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 22,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 19,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,6,7) true 20,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (3,4,8) true 23,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,8) true 27,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,8) true 25,[((-93/1000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,8) true 26,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,3) true 7,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,8) true 11,[((-347/500),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 12,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 9,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,8) false 51,[((-120089/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 52,[((-14831/125000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 15,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 16,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (0,2,8) true 42,[((-62489/500000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 4,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,7) false 2,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,8) false 43,[((-300989/500000),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 1,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 5,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 6,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,6,9) true 44,[((-81/250),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (6,7,8) false 29,[((-93/1000),[]),((-1),[6,9]),(1,[6,11]),(1,[7,8]),((-1),[7,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,5,2,8) [6,7] false) true,[((-93/125),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,5,2,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[1,5]),(1,[1,13])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.quadSupport (3,1,2,8) false (.original (.scalar 33)) [6,7] (.opposite [] [6,7] (139/10)),[((-3957/10000),[0]),((3957/10000),[0,10]),((-12927/10000),[1,2]),((12927/10000),[1,11]),((897/1000),[2,10]),((-897/1000),[11])]⟩]

def polynomialsRootpmmmpm : List Polynomial := factorsRootpmmmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpm) : ∀ p ∈ polynomialsRootpmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmmpm_sound S hp) (signsRootpmmmpm_sound S hp) (recordsRootpmmmpm_sound S hp)
  decide +kernel

def midRootpmmmpm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmmmpm : Box := [((783167/1000000),(161761/200000)),((71559/125000),(59589/100000)),((796199/1000000),(161761/200000)),((71559/125000),(128209/200000)),((14373/125000),(30421/100000)),((1281/5000),(482471/1000000)),((301989/500000),(125769/200000)),((47843/200000),(332653/1000000)),((344953/1000000),(428251/1000000)),((353557/1000000),(135311/250000)),((124167/125000),1),((57867/100000),(147819/250000)),((39779/200000),(48369/200000)),((486367/500000),1)]

def cutsRootpmmmpm : List Cut := [
   ⟨20,11,true,(142111/1000000)⟩,
   ⟨23,0,true,(300989/500000)⟩,
   ⟨24,12,true,(10571/100000)⟩,
   ⟨4,1,false,(218481/250000)⟩,
   ⟨13,0,true,(92567/125000)⟩,
   ⟨13,1,false,(369987/500000)⟩,
   ⟨13,10,true,(907613/1000000)⟩,
   ⟨13,11,true,(433439/1000000)⟩,
   ⟨12,2,true,(433439/1000000)⟩,
   ⟨14,12,true,(117487/1000000)⟩,
   ⟨8,2,true,(254673/500000)⟩,
   ⟨8,3,false,(816519/1000000)⟩,
   ⟨16,2,true,(1626/3125)⟩,
   ⟨18,0,false,(866959/1000000)⟩,
   ⟨18,3,true,(237959/500000)⟩,
   ⟨18,12,false,(57261/125000)⟩,
   ⟨18,13,true,(891767/1000000)⟩,
   ⟨21,5,true,(1571/12500)⟩,
   ⟨10,2,true,(264459/500000)⟩,
   ⟨25,4,true,(107271/1000000)⟩,
   ⟨2,4,false,(295057/500000)⟩,
   ⟨15,4,false,(65679/125000)⟩,
   ⟨11,6,false,(79163/100000)⟩,
   ⟨26,6,true,(160907/500000)⟩,
   ⟨9,8,false,(79163/100000)⟩,
   ⟨22,8,true,(160907/500000)⟩,
   ⟨5,8,false,(72793/125000)⟩,
   ⟨17,7,false,(189611/250000)⟩,
   ⟨27,5,true,(201933/1000000)⟩,
   ⟨19,9,false,(174323/250000)⟩,
   ⟨30,7,false,(63921/100000)⟩,
   ⟨29,6,true,(68893/200000)⟩,
   ⟨32,2,false,(866959/1000000)⟩,
   ⟨31,1,true,(237959/500000)⟩,
   ⟨31,3,false,(369987/500000)⟩,
   ⟨33,6,true,(106663/250000)⟩,
   ⟨0,2,true,(560101/1000000)⟩,
   ⟨34,4,false,(506107/1000000)⟩,
   ⟨36,6,true,(225403/500000)⟩,
   ⟨4,2,true,(152723/250000)⟩,
   ⟨13,0,true,(753277/1000000)⟩,
   ⟨13,1,false,(363001/500000)⟩,
   ⟨13,10,true,(465639/500000)⟩,
   ⟨13,11,true,(503537/1000000)⟩,
   ⟨14,12,true,(8287/62500)⟩,
   ⟨8,2,true,(126569/200000)⟩,
   ⟨18,0,false,(211721/250000)⟩,
   ⟨18,3,true,(127383/250000)⟩,
   ⟨18,12,false,(181517/500000)⟩,
   ⟨18,13,true,(461583/500000)⟩,
   ⟨25,4,true,(54907/500000)⟩,
   ⟨15,4,false,(443079/1000000)⟩,
   ⟨15,5,false,(590687/1000000)⟩,
   ⟨11,2,true,(168219/250000)⟩,
   ⟨11,6,false,(7441/10000)⟩,
   ⟨22,8,true,(164721/500000)⟩,
   ⟨5,8,false,(274891/500000)⟩,
   ⟨27,5,true,(107477/500000)⟩,
   ⟨19,9,false,(682013/1000000)⟩,
   ⟨30,7,false,(266839/500000)⟩,
   ⟨32,2,false,(211721/250000)⟩,
   ⟨31,1,true,(127383/250000)⟩,
   ⟨31,3,false,(363001/500000)⟩,
   ⟨33,6,true,(49979/100000)⟩,
   ⟨38,1,false,(693897/1000000)⟩,
   ⟨3,3,false,(693897/1000000)⟩,
   ⟨4,2,true,(693151/1000000)⟩,
   ⟨13,0,true,(761813/1000000)⟩,
   ⟨13,10,true,(950731/1000000)⟩,
   ⟨13,11,true,(136709/250000)⟩,
   ⟨14,12,true,(149279/1000000)⟩,
   ⟨8,2,true,(35351/50000)⟩,
   ⟨18,0,false,(829239/1000000)⟩,
   ⟨18,3,true,(33733/62500)⟩,
   ⟨18,12,false,(37931/125000)⟩,
   ⟨18,13,true,(23677/25000)⟩,
   ⟨25,4,true,(112151/1000000)⟩,
   ⟨15,4,false,(100469/250000)⟩,
   ⟨15,5,false,(140297/250000)⟩,
   ⟨11,2,true,(732757/1000000)⟩,
   ⟨11,6,false,(13801/20000)⟩,
   ⟨22,8,true,(336453/1000000)⟩,
   ⟨5,8,false,(31961/62500)⟩,
   ⟨5,9,false,(338641/500000)⟩,
   ⟨27,5,true,(46429/200000)⟩,
   ⟨19,9,false,(83597/125000)⟩,
   ⟨30,7,false,(259381/500000)⟩,
   ⟨6,9,true,(57857/250000)⟩,
   ⟨32,2,false,(829239/1000000)⟩,
   ⟨31,1,true,(33733/62500)⟩,
   ⟨33,6,true,(545227/1000000)⟩,
   ⟨4,1,false,(167671/250000)⟩,
   ⟨4,2,true,(74889/100000)⟩,
   ⟨4,10,true,(477701/500000)⟩,
   ⟨4,11,false,(125437/200000)⟩,
   ⟨13,0,true,(772349/1000000)⟩,
   ⟨13,1,false,(334661/500000)⟩,
   ⟨13,10,true,(968423/1000000)⟩,
   ⟨13,11,true,(57867/100000)⟩,
   ⟨14,12,true,(10247/62500)⟩,
   ⟨8,2,true,(191143/250000)⟩,
   ⟨8,3,false,(130073/200000)⟩,
   ⟨18,0,false,(161761/200000)⟩,
   ⟨18,3,true,(71559/125000)⟩,
   ⟨18,12,false,(48369/200000)⟩,
   ⟨18,13,true,(486367/500000)⟩,
   ⟨25,4,true,(14373/125000)⟩,
   ⟨15,4,false,(90557/250000)⟩,
   ⟨15,5,false,(530913/1000000)⟩,
   ⟨11,2,true,(783167/1000000)⟩,
   ⟨11,6,false,(125769/200000)⟩,
   ⟨11,11,false,(312371/500000)⟩,
   ⟨22,8,true,(344953/1000000)⟩,
   ⟨28,9,true,(60861/250000)⟩,
   ⟨5,8,false,(7379/15625)⟩,
   ⟨5,9,false,(135311/250000)⟩,
   ⟨27,5,true,(1281/5000)⟩,
   ⟨30,7,false,(435457/1000000)⟩,
   ⟨1,9,true,(6277/25000)⟩,
   ⟨6,9,true,(129423/500000)⟩,
   ⟨7,7,true,(114917/500000)⟩,
   ⟨7,8,false,(218463/500000)⟩,
   ⟨32,0,true,(783167/1000000)⟩,
   ⟨32,2,false,(161761/200000)⟩,
   ⟨31,1,true,(71559/125000)⟩,
   ⟨33,6,true,(301989/500000)⟩,
   ⟨33,7,false,(332653/1000000)⟩,
   ⟨33,12,true,(39779/200000)⟩,
   ⟨35,4,false,(30421/100000)⟩,
   ⟨35,5,false,(482471/1000000)⟩,
   ⟨36,1,false,(128209/200000)⟩,
   ⟨36,7,true,(47843/200000)⟩,
   ⟨37,8,false,(428251/1000000)⟩,
   ⟨37,9,true,(353557/1000000)⟩,
   ⟨3,3,false,(128209/200000)⟩,
   ⟨4,1,false,(59589/100000)⟩,
   ⟨4,2,true,(796199/1000000)⟩,
   ⟨4,10,true,(124167/125000)⟩,
   ⟨4,11,false,(147819/250000)⟩]

theorem midRootpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpm) : midRootpmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpm) : boxRootpmmmpm.Holds x := by
  have hb := midRootpmmmpm_sound S hp
  have hf := factorsRootpmmmpm_sound S hp
  have b0 : Box.Holds [((92567/125000),(866959/1000000)),((416203/1000000),(369987/500000)),((264459/500000),(879759/1000000)),((237959/500000),(816519/1000000)),((107271/1000000),(65679/125000)),((201933/1000000),(304617/500000)),((68893/200000),(79163/100000)),((87097/500000),(63921/100000)),((160907/500000),(72793/125000)),((114639/500000),(174323/250000)),((907613/1000000),1),((433439/1000000),(157181/250000)),((117487/1000000),(57261/125000)),((891767/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((753277/1000000),(211721/250000)),((127383/250000),(363001/500000)),((168219/250000),(211721/250000)),((127383/250000),(363001/500000)),((54907/500000),(443079/1000000)),((107477/500000),(590687/1000000)),((49979/100000),(7441/10000)),((87097/500000),(266839/500000)),((164721/500000),(274891/500000)),((114639/500000),(682013/1000000)),((465639/500000),1),((503537/1000000),(157181/250000)),((8287/62500),(181517/500000)),((461583/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((772349/1000000),(829239/1000000)),((33733/62500),(167671/250000)),((74889/100000),(829239/1000000)),((33733/62500),(693897/1000000)),((112151/1000000),(100469/250000)),((46429/200000),(140297/250000)),((545227/1000000),(13801/20000)),((87097/500000),(259381/500000)),((336453/1000000),(31961/62500)),((57857/250000),(83597/125000)),((477701/500000),1),((136709/250000),(125437/200000)),((149279/1000000),(37931/125000)),((23677/25000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmmpm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((783167/1000000),(161761/200000)),((71559/125000),(334661/500000)),((783167/1000000),(161761/200000)),((71559/125000),(130073/200000)),((14373/125000),(90557/250000)),((1281/5000),(530913/1000000)),((301989/500000),(125769/200000)),((114917/500000),(332653/1000000)),((344953/1000000),(218463/500000)),((129423/500000),(135311/250000)),((968423/1000000),1),((57867/100000),(312371/500000)),((39779/200000),(48369/200000)),((486367/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmmpm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((783167/1000000),(161761/200000)),((71559/125000),(59589/100000)),((796199/1000000),(161761/200000)),((71559/125000),(128209/200000)),((14373/125000),(30421/100000)),((1281/5000),(482471/1000000)),((301989/500000),(125769/200000)),((47843/200000),(332653/1000000)),((344953/1000000),(428251/1000000)),((353557/1000000),(135311/250000)),((124167/125000),1),((57867/100000),(147819/250000)),((39779/200000),(48369/200000)),((486367/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpmmmpm.drop 128).take 11) (by decide +kernel)
  exact b4

theorem terminalRootpmmmpm_checked : emptyBox polynomialsRootpmmmpm[13]! boxRootpmmmpm = true := by decide +kernel

theorem caseRootpmmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmmpm) : False :=
  by
  apply emptyBox_sound terminalRootpmmmpm_checked (boxRootpmmmpm_sound S hp)
  apply factorsRootpmmmpm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmmpm) (n := 13) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
