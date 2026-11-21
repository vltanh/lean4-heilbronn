module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootppmpmm. -/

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

def pathRootppmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) false]

def inputRootppmpmm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmm) : inputRootppmpmm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootppmpmm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (157/250) .box,
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false)]

def tableRootppmpmm : List SFact := conclusions (initial ++ pathRootppmpmm) traceRootppmpmm

theorem signsRootppmpmm_checked :
    replaySigns inputRootppmpmm (initial ++ pathRootppmpmm) traceRootppmpmm = some tableRootppmpmm := by decide +kernel

theorem signsRootppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmm) : AllHold (SFact.Holds V) tableRootppmpmm :=
  S.stage_signs hp (inputRootppmpmm_sound S hp) signsRootppmpmm_checked

def seedsRootppmpmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,3,8) false [6],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,8,9) false [6],(279/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000))]

def ancestorsRootppmpmm : Array Endpoint := #[
   ]

theorem seedsRootppmpmm_checked :
    (seedsRootppmpmm.all (fun (b,v) => b.check inputRootppmpmm tableRootppmpmm ancestorsRootppmpmm v)) = true := by decide +kernel

def stepsRootppmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [26,8,2],⟨135,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [26,14,9],⟨16,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [9,2,1,10,28],⟨35,true,(5147/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [22,1,14,29,27],⟨36,true,(104241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [29,26,2],⟨135,false,(35053/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [14,30,26],⟨16,false,(699759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [12],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [30,2,1,10,32],⟨35,true,(13261/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [22,1,14,34,31],⟨36,true,(13267/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,23,5,18,1,20,33],⟨68,true,(71677/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [34,26,2],⟨135,false,(87239/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [14,35,26],⟨16,false,(87233/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [35,2,1,10,38],⟨35,true,(106629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [22,1,14,39,37],⟨36,true,(106687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [39,26,2],⟨135,false,(697371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [14,40,26],⟨16,false,(697313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [40,2,1,10,42],⟨35,true,(53393/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [22,1,14,43,41],⟨36,true,(106791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [43,26,2],⟨135,false,(348607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [14,44,26],⟨16,false,(697209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [44,2,1,10,46],⟨35,true,(1669/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [22,1,14,47,45],⟨36,true,(106819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [47,26,2],⟨135,false,(21787/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [14,48,26],⟨16,false,(697181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [48,2,1,10,50],⟨35,true,(13353/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [22,1,14,51,49],⟨36,true,(13353/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [51,26,2],⟨135,false,(87147/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [14,52,26],⟨16,false,(87147/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [52,2,1,10,54],⟨35,true,(53413/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [22,1,14,55,53],⟨36,true,(53413/500000)⟩⟩]

def recordsRootppmpmm : Array Endpoint := recordsThrough seedsRootppmpmm stepsRootppmpmm 30

theorem recordsRootppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmm) : RecordsHold A recordsRootppmpmm := by
  have hsigns := signsRootppmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmm_sound S hp) records_empty seedsRootppmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmm stepsRootppmpmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmm stepsRootppmpmm 30) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpmm.drop 24).take 6) (by decide +kernel)
  exact h1

def factorsRootppmpmm : List PhysicalFactor := [
   ⟨.endpoint (1,2,3) true 33,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,8) false 19,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) true 21,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (3,8,9) false 24,[((-279/1000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (1,2,5) false 11,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 15,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,8) false 16,[((-279/1000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,5) false 13,[((-279/1000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 14,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 17,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 6,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,5) true 55,[((-53413/500000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 56,[((-53413/500000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 3,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) false 10,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,8) false 36,[((-71677/500000),[]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (5,7,9) true 25,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩]

def polynomialsRootppmpmm : List Polynomial := factorsRootppmpmm.map PhysicalFactor.polynomial

theorem factorsRootppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmm) : ∀ p ∈ polynomialsRootppmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpmm_sound S hp) (signsRootppmpmm_sound S hp) (recordsRootppmpmm_sound S hp)
  decide +kernel

def midRootppmpmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootppmpmm : Box := [((347/500),(219037/250000)),((416203/1000000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(86563/100000)),((45057/200000),(186451/250000)),((53771/250000),(54073/62500)),((101683/200000),(432719/500000)),((171363/250000),1),((21703/200000),(342487/1000000)),((53073/500000),(65087/125000)),((420209/500000),1)]

def cutsRootppmpmm : List Cut := [
   ⟨10,11,true,(105749/1000000)⟩,
   ⟨14,0,true,(347/500)⟩,
   ⟨15,12,true,(10571/100000)⟩,
   ⟨0,2,false,(758873/1000000)⟩,
   ⟨3,11,false,(265853/500000)⟩,
   ⟨6,11,false,(258949/500000)⟩,
   ⟨9,3,true,(409631/1000000)⟩,
   ⟨9,13,true,(83653/100000)⟩,
   ⟨11,5,true,(105749/1000000)⟩,
   ⟨16,4,true,(10571/100000)⟩,
   ⟨17,6,true,(317131/1000000)⟩,
   ⟨2,8,true,(38029/200000)⟩,
   ⟨5,9,true,(101683/200000)⟩,
   ⟨18,5,true,(32177/250000)⟩,
   ⟨19,7,true,(17689/100000)⟩,
   ⟨7,5,false,(293991/500000)⟩,
   ⟨20,8,true,(6639/31250)⟩,
   ⟨8,7,false,(748423/1000000)⟩,
   ⟨12,5,true,(2923/20000)⟩,
   ⟨13,7,true,(112399/500000)⟩,
   ⟨22,11,false,(709/2000)⟩,
   ⟨1,1,false,(107201/125000)⟩,
   ⟨4,4,false,(152357/250000)⟩,
   ⟨20,8,true,(53657/250000)⟩,
   ⟨21,3,false,(107201/125000)⟩,
   ⟨22,11,false,(171707/500000)⟩,
   ⟨10,11,true,(108441/1000000)⟩,
   ⟨1,1,false,(857019/1000000)⟩,
   ⟨9,0,false,(438157/500000)⟩,
   ⟨9,13,true,(840159/1000000)⟩,
   ⟨16,4,true,(53063/500000)⟩,
   ⟨4,4,false,(607961/1000000)⟩,
   ⟨17,6,true,(318379/1000000)⟩,
   ⟨7,5,false,(584851/1000000)⟩,
   ⟨20,8,true,(214693/1000000)⟩,
   ⟨8,7,false,(186481/250000)⟩,
   ⟨12,5,true,(2286/15625)⟩,
   ⟨13,7,true,(112631/500000)⟩,
   ⟨21,3,false,(857019/1000000)⟩,
   ⟨22,11,false,(85631/250000)⟩,
   ⟨10,11,true,(21703/200000)⟩,
   ⟨15,12,true,(53063/500000)⟩,
   ⟨1,1,false,(428501/500000)⟩,
   ⟨9,0,false,(219037/250000)⟩,
   ⟨9,3,true,(410047/1000000)⟩,
   ⟨9,13,true,(105051/125000)⟩,
   ⟨16,4,true,(53073/500000)⟩,
   ⟨4,4,false,(607749/1000000)⟩,
   ⟨17,6,true,(318439/1000000)⟩,
   ⟨7,5,false,(5847/10000)⟩,
   ⟨20,8,true,(215067/1000000)⟩,
   ⟨8,7,false,(186451/250000)⟩,
   ⟨13,7,true,(45057/200000)⟩,
   ⟨21,3,false,(428501/500000)⟩,
   ⟨22,11,false,(342487/1000000)⟩,
   ⟨15,12,true,(53073/500000)⟩,
   ⟨9,3,true,(410067/1000000)⟩,
   ⟨9,13,true,(420209/500000)⟩,
   ⟨20,8,true,(53771/250000)⟩]

theorem midRootppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmm) : midRootppmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmm) : boxRootppmpmm.Holds x := by
  have hb := midRootppmpmm_sound S hp
  have hf := factorsRootppmpmm_sound S hp
  have b0 : Box.Holds [((347/500),(438157/500000)),((416203/1000000),(857019/1000000)),((93/250),(758873/1000000)),((409631/1000000),(107201/125000)),((53063/500000),(607961/1000000)),((2923/20000),(293991/500000)),((317131/1000000),(86563/100000)),((112399/500000),(748423/1000000)),((53657/250000),(54073/62500)),((101683/200000),(432719/500000)),((171363/250000),1),((108441/1000000),(171707/500000)),((10571/100000),(65087/125000)),((840159/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(219037/250000)),((416203/1000000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(86563/100000)),((45057/200000),(186451/250000)),((53771/250000),(54073/62500)),((101683/200000),(432719/500000)),((171363/250000),1),((21703/200000),(342487/1000000)),((53073/500000),(65087/125000)),((420209/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmpmm.drop 32).take 27) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
