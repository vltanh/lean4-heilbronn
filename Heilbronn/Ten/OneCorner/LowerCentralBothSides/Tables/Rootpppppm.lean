module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpppppm. -/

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

def pathRootpppppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) true,Bracket.fact (3,5,7) false]

def inputRootpppppm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpppppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppm) : inputRootpppppm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpppppm : List SignStep := [
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 4 9 true ⟨(3,7,8),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨7,3,6,8,9⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨8,2,4,6,7⟩ (Bracket.fact (8,4,6) true),
   .plucker ⟨8,2,6,7,9⟩ (Bracket.fact (8,6,9) false)]

def tableRootpppppm : List SFact := conclusions (initial ++ pathRootpppppm) traceRootpppppm

theorem signsRootpppppm_checked :
    replaySigns inputRootpppppm (initial ++ pathRootpppppm) traceRootpppppm = some tableRootpppppm := by decide +kernel

theorem signsRootpppppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppm) : AllHold (SFact.Holds V) tableRootpppppm :=
  S.stage_signs hp (inputRootpppppm_sound S hp) signsRootpppppm_checked

def seedsRootpppppm : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,8,9) true [6,7],(347/500)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,8) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [7],(279/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) true [7],(279/1000)),
   (.cap (2,3,4) true .box,(157/250)),
   (.cap (2,3,9) true .box,(217171/250000)),
   (.cap (2,4,8) false .box,(157/250))]

def ancestorsRootpppppm : Array Endpoint := #[
   ]

theorem seedsRootpppppm_checked :
    (seedsRootpppppm.all (fun (b,v) => b.check inputRootpppppm tableRootpppppm ancestorsRootpppppm v)) = true := by decide +kernel

def stepsRootpppppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [22,6,9],⟨369,false,(170671/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,8,9⟩)) [7,12,8,11,21],⟨389,true,(58273/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [8,19,9,18,24],⟨279,true,(10721/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,9))) [21,8,12],⟨249,true,(159/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [27,25,10,12,22],⟨489,true,(9563/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [23,10,28],⟨249,true,(16163/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [7,28,10,11,23],⟨389,true,(23387/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [29,30,10,12,22],⟨489,true,(19211/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [23,10,31],⟨249,true,(32411/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [7,31,10,11,23],⟨389,true,(58499/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [32,33,10,12,22],⟨489,true,(24031/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [23,10,34],⟨249,true,(40531/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [7,34,10,11,23],⟨389,true,(7313/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,4,8⟩)) [35,36,10,12,22],⟨489,true,(19227/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [7,37,10,11,23],⟨389,true,(11701/100000)⟩⟩]

def recordsRootpppppm : Array Endpoint := recordsThrough seedsRootpppppm stepsRootpppppm 15

theorem recordsRootpppppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppm) : RecordsHold A recordsRootpppppm := by
  have hsigns := signsRootpppppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppppm_sound S hp) records_empty seedsRootpppppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppppm stepsRootpppppm 15) :=
    S.run_area hsigns hbase (ss := (stepsRootpppppm.drop 0).take 15) (by decide +kernel)
  exact h0

def factorsRootpppppm : List PhysicalFactor := [
   ⟨.quadArea (3,9,2,8) false (.original (.scalar 22)) [6,7] 8 38 7 10,[((-32271/500000),[]),((-81101/100000),[1,2]),((81101/100000),[1,11]),((217171/250000),[2,10]),((-28837/500000),[2,12]),((-28837/500000),[10,13]),((-217171/250000),[11]),((28837/500000),[11,12]),((28837/500000),[13])]⟩,
   ⟨.endpoint (2,3,8) false 7,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) true 26,[((-10721/100000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 10,[((-347/500),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,6,9) true 9,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 11,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,8) true 17,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,8,9) false 38,[((-11701/100000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,8) true 14,[((-93/1000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 13,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 15,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,9) false 16,[((-279/1000),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (1,2,5) false 4,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 5,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,8) true 3,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 2,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (6,7,9) true 19,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,8,9) true 20,[((-279/1000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (2,8,7,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,9]),(1,[5,8]),((-1),[8,11]),(1,[9,10])]⟩]

def polynomialsRootpppppm : List Polynomial := factorsRootpppppm.map PhysicalFactor.polynomial

theorem factorsRootpppppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppm) : ∀ p ∈ polynomialsRootpppppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppppm_sound S hp) (signsRootpppppm_sound S hp) (recordsRootpppppm_sound S hp)
  decide +kernel

def midRootpppppm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpppppm : Box := [((65389/125000),(410413/500000)),((416203/1000000),(632337/1000000)),((65389/125000),(410413/500000)),((93/250),(632337/1000000)),((113291/1000000),(405743/1000000)),((147073/1000000),(131673/250000)),((156321/500000),(199129/250000)),((87097/500000),(601883/1000000)),((9821/40000),(160869/200000)),((148127/500000),(432719/500000)),((459877/500000),1),((363811/1000000),(157181/250000)),((113291/1000000),(240923/1000000)),((431273/500000),1)]

def cutsRootpppppm : List Cut := [
   ⟨14,11,true,(105749/1000000)⟩,
   ⟨16,12,true,(10571/100000)⟩,
   ⟨3,1,false,(322587/500000)⟩,
   ⟨3,10,true,(228747/250000)⟩,
   ⟨3,11,true,(354929/1000000)⟩,
   ⟨3,12,false,(240923/1000000)⟩,
   ⟨3,13,true,(854381/1000000)⟩,
   ⟨5,2,true,(425209/1000000)⟩,
   ⟨5,3,false,(842277/1000000)⟩,
   ⟨7,2,true,(53969/125000)⟩,
   ⟨13,0,false,(873739/1000000)⟩,
   ⟨15,5,true,(144147/1000000)⟩,
   ⟨8,2,true,(442911/1000000)⟩,
   ⟨17,4,true,(106439/1000000)⟩,
   ⟨12,4,false,(54037/125000)⟩,
   ⟨12,5,false,(117089/200000)⟩,
   ⟨10,6,false,(2057/2500)⟩,
   ⟨6,8,false,(2057/2500)⟩,
   ⟨2,8,true,(224211/1000000)⟩,
   ⟨9,7,false,(717317/1000000)⟩,
   ⟨18,8,true,(11539/50000)⟩,
   ⟨11,7,false,(33553/50000)⟩,
   ⟨19,7,false,(640151/1000000)⟩,
   ⟨21,2,false,(873739/1000000)⟩,
   ⟨20,3,false,(322587/500000)⟩,
   ⟨0,2,true,(14933/31250)⟩,
   ⟨22,9,true,(138879/500000)⟩,
   ⟨16,12,true,(106439/1000000)⟩,
   ⟨1,2,true,(51423/100000)⟩,
   ⟨3,1,false,(32197/50000)⟩,
   ⟨3,10,true,(457723/500000)⟩,
   ⟨3,11,true,(88941/250000)⟩,
   ⟨3,13,true,(855167/1000000)⟩,
   ⟨13,0,false,(413687/500000)⟩,
   ⟨15,5,true,(144423/1000000)⟩,
   ⟨17,4,true,(112403/1000000)⟩,
   ⟨12,4,false,(419133/1000000)⟩,
   ⟨12,5,false,(538529/1000000)⟩,
   ⟨10,6,false,(164091/200000)⟩,
   ⟨6,8,false,(164091/200000)⟩,
   ⟨4,6,true,(146537/500000)⟩,
   ⟨18,8,true,(116119/500000)⟩,
   ⟨19,7,false,(30511/50000)⟩,
   ⟨21,2,false,(413687/500000)⟩,
   ⟨20,3,false,(32197/50000)⟩,
   ⟨22,9,true,(140611/500000)⟩,
   ⟨16,12,true,(112403/1000000)⟩,
   ⟨1,2,true,(103013/200000)⟩,
   ⟨3,1,false,(7923/12500)⟩,
   ⟨3,10,true,(229799/250000)⟩,
   ⟨3,11,true,(90687/250000)⟩,
   ⟨3,13,true,(861589/1000000)⟩,
   ⟨13,0,false,(206259/250000)⟩,
   ⟨15,5,true,(36681/250000)⟩,
   ⟨17,4,true,(56361/500000)⟩,
   ⟨12,4,false,(102099/250000)⟩,
   ⟨12,5,false,(132897/250000)⟩,
   ⟨10,6,false,(4999/6250)⟩,
   ⟨6,8,false,(806459/1000000)⟩,
   ⟨4,6,true,(19311/62500)⟩,
   ⟨2,8,true,(117253/500000)⟩,
   ⟨18,8,true,(243847/1000000)⟩,
   ⟨19,7,false,(603443/1000000)⟩,
   ⟨21,2,false,(206259/250000)⟩,
   ⟨20,3,false,(7923/12500)⟩,
   ⟨22,9,true,(36773/125000)⟩,
   ⟨16,12,true,(56361/500000)⟩,
   ⟨1,2,true,(522049/1000000)⟩,
   ⟨3,1,false,(6333/10000)⟩,
   ⟨3,10,true,(919397/1000000)⟩,
   ⟨3,11,true,(363129/1000000)⟩,
   ⟨3,13,true,(861933/1000000)⟩,
   ⟨13,0,false,(410769/500000)⟩,
   ⟨15,5,true,(146849/1000000)⟩,
   ⟨17,4,true,(56601/500000)⟩,
   ⟨12,4,false,(406897/1000000)⟩,
   ⟨12,5,false,(527839/1000000)⟩,
   ⟨10,6,false,(798661/1000000)⟩,
   ⟨6,8,false,(805711/1000000)⟩,
   ⟨4,6,true,(311631/1000000)⟩,
   ⟨18,8,true,(244451/1000000)⟩,
   ⟨19,7,false,(602323/1000000)⟩,
   ⟨21,2,false,(410769/500000)⟩,
   ⟨20,3,false,(6333/10000)⟩,
   ⟨22,9,true,(14751/50000)⟩,
   ⟨16,12,true,(56601/500000)⟩,
   ⟨1,2,true,(52243/100000)⟩,
   ⟨3,1,false,(632487/1000000)⟩,
   ⟨3,10,true,(459849/500000)⟩,
   ⟨3,11,true,(72741/200000)⟩,
   ⟨3,13,true,(17249/20000)⟩,
   ⟨13,0,false,(205297/250000)⟩,
   ⟨15,5,true,(73519/500000)⟩,
   ⟨17,4,true,(453/4000)⟩,
   ⟨12,4,false,(405987/1000000)⟩,
   ⟨12,5,false,(65889/125000)⟩,
   ⟨10,6,false,(79687/100000)⟩,
   ⟨6,8,false,(80457/100000)⟩,
   ⟨4,6,true,(312423/1000000)⟩,
   ⟨18,8,true,(122679/500000)⟩,
   ⟨19,7,false,(300989/500000)⟩,
   ⟨21,2,false,(205297/250000)⟩,
   ⟨20,3,false,(632487/1000000)⟩,
   ⟨22,9,true,(296053/1000000)⟩,
   ⟨16,12,true,(453/4000)⟩,
   ⟨1,2,true,(261503/500000)⟩,
   ⟨3,1,false,(316203/500000)⟩,
   ⟨3,10,true,(919729/1000000)⟩,
   ⟨3,11,true,(181881/500000)⟩,
   ⟨3,13,true,(431251/500000)⟩,
   ⟨13,0,false,(205223/250000)⟩,
   ⟨15,5,true,(147057/1000000)⟩,
   ⟨17,4,true,(113291/1000000)⟩,
   ⟨12,4,false,(6341/15625)⟩,
   ⟨12,5,false,(263389/500000)⟩,
   ⟨10,6,false,(796689/1000000)⟩,
   ⟨6,8,false,(402227/500000)⟩,
   ⟨4,6,true,(39073/125000)⟩,
   ⟨18,8,true,(30681/125000)⟩,
   ⟨19,7,false,(601909/1000000)⟩,
   ⟨21,0,true,(261503/500000)⟩,
   ⟨21,2,false,(205223/250000)⟩,
   ⟨20,3,false,(316203/500000)⟩,
   ⟨22,9,true,(37021/125000)⟩,
   ⟨16,12,true,(113291/1000000)⟩,
   ⟨1,2,true,(523063/1000000)⟩,
   ⟨3,1,false,(632337/1000000)⟩,
   ⟨3,10,true,(459877/500000)⟩,
   ⟨3,11,true,(363811/1000000)⟩,
   ⟨3,13,true,(431273/500000)⟩,
   ⟨13,0,false,(820849/1000000)⟩,
   ⟨15,5,true,(147073/1000000)⟩,
   ⟨12,4,false,(405743/1000000)⟩,
   ⟨12,5,false,(526711/1000000)⟩,
   ⟨10,6,false,(159307/200000)⟩,
   ⟨6,8,false,(201089/250000)⟩,
   ⟨4,6,true,(156321/500000)⟩,
   ⟨18,8,true,(9821/40000)⟩,
   ⟨19,7,false,(601883/1000000)⟩,
   ⟨21,0,true,(523063/1000000)⟩,
   ⟨21,2,false,(820849/1000000)⟩,
   ⟨20,3,false,(632337/1000000)⟩,
   ⟨22,9,true,(148127/500000)⟩,
   ⟨1,2,true,(65389/125000)⟩,
   ⟨13,0,false,(410413/500000)⟩,
   ⟨12,5,false,(131673/250000)⟩,
   ⟨10,6,false,(199129/250000)⟩,
   ⟨6,8,false,(160869/200000)⟩,
   ⟨21,0,true,(65389/125000)⟩,
   ⟨21,2,false,(410413/500000)⟩]

theorem midRootpppppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppm) : midRootpppppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppm) : boxRootpppppm.Holds x := by
  have hb := midRootpppppm_sound S hp
  have hf := factorsRootpppppm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(873739/1000000)),((416203/1000000),(32197/50000)),((51423/100000),(873739/1000000)),((93/250),(322587/500000)),((106439/1000000),(54037/125000)),((144147/1000000),(117089/200000)),((11593/50000),(2057/2500)),((87097/500000),(640151/1000000)),((11539/50000),(2057/2500)),((138879/500000),(432719/500000)),((457723/500000),1),((88941/250000),(157181/250000)),((106439/1000000),(240923/1000000)),((854381/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((522713/1000000),(206259/250000)),((416203/1000000),(7923/12500)),((103013/200000),(206259/250000)),((93/250),(32197/50000)),((56361/500000),(102099/250000)),((36681/250000),(132897/250000)),((19311/62500),(4999/6250)),((87097/500000),(603443/1000000)),((243847/1000000),(806459/1000000)),((140611/500000),(432719/500000)),((229799/250000),1),((90687/250000),(157181/250000)),((112403/1000000),(240923/1000000)),((861589/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppppm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((522713/1000000),(205297/250000)),((416203/1000000),(632487/1000000)),((52243/100000),(410769/500000)),((93/250),(6333/10000)),((453/4000),(405987/1000000)),((73519/500000),(65889/125000)),((311631/1000000),(798661/1000000)),((87097/500000),(602323/1000000)),((244451/1000000),(805711/1000000)),((14751/50000),(432719/500000)),((459849/500000),1),((72741/200000),(157181/250000)),((56601/500000),(240923/1000000)),((17249/20000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpppppm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((261503/500000),(205223/250000)),((416203/1000000),(632337/1000000)),((523063/1000000),(205223/250000)),((93/250),(316203/500000)),((113291/1000000),(6341/15625)),((147057/1000000),(263389/500000)),((39073/125000),(796689/1000000)),((87097/500000),(601909/1000000)),((30681/125000),(402227/500000)),((37021/125000),(432719/500000)),((459877/500000),1),((181881/500000),(157181/250000)),((113291/1000000),(240923/1000000)),((431251/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpppppm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((65389/125000),(410413/500000)),((416203/1000000),(632337/1000000)),((65389/125000),(410413/500000)),((93/250),(632337/1000000)),((113291/1000000),(405743/1000000)),((147073/1000000),(131673/250000)),((156321/500000),(199129/250000)),((87097/500000),(601883/1000000)),((9821/40000),(160869/200000)),((148127/500000),(432719/500000)),((459877/500000),1),((363811/1000000),(157181/250000)),((113291/1000000),(240923/1000000)),((431273/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpppppm.drop 128).take 22) (by decide +kernel)
  exact b4

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
