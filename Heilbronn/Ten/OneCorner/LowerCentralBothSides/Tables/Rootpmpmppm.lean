module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmpmppm. -/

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

def pathRootpmpmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) true,Bracket.fact (0,3,5) false]

def inputRootpmpmppm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppm) : inputRootpmpmppm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmpmppm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,5,9),[],3,Bracket.fact (5,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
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
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(1,3,4),[6],7,Bracket.fact (1,3,7) false⟩ true (157/250) .box,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmpmppm : List SFact := conclusions (initial ++ pathRootpmpmppm) traceRootpmpmppm

theorem signsRootpmpmppm_checked :
    replaySigns inputRootpmpmppm (initial ++ pathRootpmpmppm) traceRootpmpmppm = some tableRootpmpmppm := by decide +kernel

theorem signsRootpmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppm) : AllHold (SFact.Holds V) tableRootpmpmppm :=
  S.stage_signs hp (inputRootpmpmppm_sound S hp) signsRootpmpmppm_checked

def seedsRootpmpmppm : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [7],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(93/250)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,8) false [7],(279/1000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,4,8) false .box,(217171/250000))]

def ancestorsRootpmpmppm : Array Endpoint := #[
   ]

theorem seedsRootpmpmppm_checked :
    (seedsRootpmpmppm.all (fun (b,v) => b.check inputRootpmpmppm tableRootpmpmppm ancestorsRootpmpmppm v)) = true := by decide +kernel

def stepsRootpmpmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [30,3,8],⟨245,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [23,13,24,12,33],⟨128,true,(5147/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [23,15,27,12,32],⟨234,true,(104167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [35,0,15,3,12,7,31],⟨45,true,(111679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [4,17,10,11,5,16,29],⟨267,true,(96421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [30,3,36],⟨245,false,(692321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [37,14,20],⟨126,true,(282421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [15],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [12],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [12,17,14,15,40],⟨147,true,(1961/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [35,34,21,12,40],⟨248,true,(104389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [43,13,24,12,38],⟨128,true,(6703/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [43,15,27,12,32],⟨234,true,(4313/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [45,0,15,3,12,7,40],⟨45,true,(34853/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [30,3,46],⟨245,false,(166147/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [45,44,21,12,40],⟨248,true,(26389/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [48,13,24,12,47],⟨128,true,(55943/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [48,15,27,12,32],⟨234,true,(541/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [50,0,15,3,12,7,40],⟨45,true,(139461/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [30,3,51],⟨245,false,(664539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [50,49,21,12,40],⟨248,true,(106307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [53,13,24,12,52],⟨128,true,(14/125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [53,15,27,12,32],⟨234,true,(108441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [55,0,15,3,12,7,40],⟨45,true,(34873/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [30,3,56],⟨245,false,(166127/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [55,54,21,12,40],⟨248,true,(53181/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [58,13,24,12,57],⟨128,true,(112013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [58,15,27,12,32],⟨234,true,(108459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [60,0,15,3,12,7,40],⟨45,true,(69747/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [30,3,61],⟨245,false,(332253/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [60,59,21,12,40],⟨248,true,(106367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [63,13,24,12,62],⟨128,true,(56007/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 8)) [12,28,63,16,64,26,32],⟨236,true,(48839/500000)⟩⟩]

def recordsRootpmpmppm : Array Endpoint := recordsThrough seedsRootpmpmppm stepsRootpmpmppm 33

theorem recordsRootpmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppm) : RecordsHold A recordsRootpmpmppm := by
  have hsigns := signsRootpmpmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmppm_sound S hp) records_empty seedsRootpmpmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpmppm stepsRootpmpmppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmpmppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmpmppm stepsRootpmpmppm 33) :=
    S.run_area hsigns h0 (ss := (stepsRootpmpmppm.drop 24).take 9) (by decide +kernel)
  exact h1

def factorsRootpmpmppm : List PhysicalFactor := [
   ⟨.endpoint (2,3,4) true 41,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 21,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) true 22,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) false 25,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (1,2,4) true 12,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,3,7) false 17,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 18,[((-279/1000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) true 16,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,8) false 19,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (0,2,7) true 5,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 4,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 7,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 1,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 9,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.quadSupport (2,3,6,1) true (.original (.contact 0)) [7] (.opposite [7] [] (149/20)),[((-13857/20000),[0]),(1,[0,1,2]),((-1),[0,1,7]),((-1),[0,2,6]),((13857/20000),[0,6]),(1,[0,7]),((-13857/20000),[1,2]),((13857/20000),[1,7])]⟩]

def polynomialsRootpmpmppm : List Polynomial := factorsRootpmpmppm.map PhysicalFactor.polynomial

theorem factorsRootpmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppm) : ∀ p ∈ polynomialsRootpmpmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmpmppm_sound S hp) (signsRootpmpmppm_sound S hp) (recordsRootpmpmppm_sound S hp)
  decide +kernel

def midRootpmpmppm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmpmppm : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((461749/1000000),(879759/1000000)),((8257/15625),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(19661/25000)),((71121/125000),(864527/1000000)),((174723/1000000),(672629/1000000)),((317247/1000000),(19669/25000)),((690737/1000000),1),((105749/1000000),(137761/500000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootpmpmppm : List Cut := [
   ⟨10,11,true,(105749/1000000)⟩,
   ⟨14,12,true,(10571/100000)⟩,
   ⟨0,3,true,(380947/1000000)⟩,
   ⟨4,3,true,(131169/250000)⟩,
   ⟨6,11,false,(15019/25000)⟩,
   ⟨8,11,false,(69073/250000)⟩,
   ⟨11,5,true,(105749/1000000)⟩,
   ⟨15,4,true,(10571/100000)⟩,
   ⟨12,7,true,(317247/1000000)⟩,
   ⟨16,6,true,(317131/1000000)⟩,
   ⟨9,9,true,(317247/1000000)⟩,
   ⟨3,8,false,(672629/1000000)⟩,
   ⟨7,7,true,(485251/1000000)⟩,
   ⟨17,4,true,(128809/1000000)⟩,
   ⟨2,6,false,(19661/25000)⟩,
   ⟨13,4,true,(225913/1000000)⟩,
   ⟨13,5,false,(454067/1000000)⟩,
   ⟨5,9,false,(19669/25000)⟩,
   ⟨18,1,true,(131169/250000)⟩,
   ⟨19,0,true,(131169/250000)⟩,
   ⟨20,2,true,(461749/1000000)⟩,
   ⟨21,7,true,(2001/4000)⟩,
   ⟨1,10,true,(687521/1000000)⟩,
   ⟨4,3,true,(526003/1000000)⟩,
   ⟨8,11,false,(276023/1000000)⟩,
   ⟨7,7,true,(568187/1000000)⟩,
   ⟨18,1,true,(526003/1000000)⟩,
   ⟨19,0,true,(526003/1000000)⟩,
   ⟨1,10,true,(688689/1000000)⟩,
   ⟨4,3,true,(105379/200000)⟩,
   ⟨8,11,false,(275841/1000000)⟩,
   ⟨7,7,true,(568471/1000000)⟩,
   ⟨18,1,true,(105379/200000)⟩,
   ⟨19,0,true,(105379/200000)⟩,
   ⟨1,10,true,(344737/500000)⟩,
   ⟨4,3,true,(131873/250000)⟩,
   ⟨8,11,false,(275719/1000000)⟩,
   ⟨7,7,true,(568661/1000000)⟩,
   ⟨18,1,true,(131873/250000)⟩,
   ⟨19,0,true,(131873/250000)⟩,
   ⟨1,10,true,(689999/1000000)⟩,
   ⟨4,3,true,(52789/100000)⟩,
   ⟨8,11,false,(275637/1000000)⟩,
   ⟨7,7,true,(568789/1000000)⟩,
   ⟨18,1,true,(52789/100000)⟩,
   ⟨19,0,true,(52789/100000)⟩,
   ⟨1,10,true,(690349/1000000)⟩,
   ⟨4,3,true,(105631/200000)⟩,
   ⟨8,11,false,(137791/500000)⟩,
   ⟨7,7,true,(284437/500000)⟩,
   ⟨18,1,true,(105631/200000)⟩,
   ⟨19,0,true,(105631/200000)⟩,
   ⟨1,10,true,(345291/500000)⟩,
   ⟨4,3,true,(528331/1000000)⟩,
   ⟨8,11,false,(137773/500000)⟩,
   ⟨7,7,true,(56893/100000)⟩,
   ⟨18,1,true,(528331/1000000)⟩,
   ⟨19,0,true,(528331/1000000)⟩,
   ⟨1,10,true,(690737/1000000)⟩,
   ⟨4,3,true,(8257/15625)⟩,
   ⟨8,11,false,(137761/500000)⟩,
   ⟨7,7,true,(71121/125000)⟩,
   ⟨18,1,true,(8257/15625)⟩,
   ⟨19,0,true,(8257/15625)⟩]

theorem midRootpmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppm) : midRootpmpmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmpmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmpmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppm) : boxRootpmpmppm.Holds x := by
  have hb := midRootpmpmppm_sound S hp
  have hf := factorsRootpmpmppm_sound S hp
  have b0 : Box.Holds [((526003/1000000),(10997/12500)),((526003/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((105379/200000),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(19661/25000)),((568471/1000000),(864527/1000000)),((174723/1000000),(672629/1000000)),((317247/1000000),(19669/25000)),((688689/1000000),1),((105749/1000000),(275841/1000000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmpmppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((461749/1000000),(879759/1000000)),((8257/15625),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(19661/25000)),((71121/125000),(864527/1000000)),((174723/1000000),(672629/1000000)),((317247/1000000),(19669/25000)),((690737/1000000),1),((105749/1000000),(137761/500000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmpmppm.drop 32).take 32) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
