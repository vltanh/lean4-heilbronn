module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmm

/-! Exact signed and affine deductions for rootppmpmmp. -/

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

def pathRootppmpmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) false,Bracket.fact (2,4,6) true]

def inputRootppmpmmp : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(171459/200000)),((45057/200000),(186451/250000)),((53771/250000),(857179/1000000)),((101683/200000),(86261/100000)),((356243/500000),1),((21703/200000),(342487/1000000)),((53073/500000),(227731/500000)),((420209/500000),1)]

theorem inputRootppmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmp) : inputRootppmpmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmmp) (by decide +kernel) hp))) (boxRootppmpmm_sound S (scope_sound (earlier := pathRootppmpmm) (later := pathRootppmpmmp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmmp : List SignStep := [
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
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
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (145488661/250000000) .box,
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false)]

def tableRootppmpmmp : List SFact := conclusions (initial ++ pathRootppmpmmp) traceRootppmpmmp

theorem signsRootppmpmmp_checked :
    replaySigns inputRootppmpmmp (initial ++ pathRootppmpmmp) traceRootppmpmmp = some tableRootppmpmmp := by decide +kernel

theorem signsRootppmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmp) : AllHold (SFact.Holds V) tableRootppmpmmp :=
  S.stage_signs hp (inputRootppmpmmp_sound S hp) signsRootppmpmmp_checked

def seedsRootppmpmmp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(36302099/125000000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,8) false,(123616321/250000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9729381/62500000)),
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
   (.floor (1,4,8) false,(307079581359/1000000000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(219037/250000)),
   (.cap (0,1,4) false .box,(93857573537/125000000000)),
   (.cap (0,3,9) true .box,(120064211/125000000))]

def ancestorsRootppmpmmp : Array Endpoint := #[
   ]

theorem seedsRootppmpmmp_checked :
    (seedsRootppmpmmp.all (fun (b,v) => b.check inputRootppmpmmp tableRootppmpmmp ancestorsRootppmpmmp v)) = true := by decide +kernel

def stepsRootppmpmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [27,7,2],⟨135,false,(172537/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [27,13,8],⟨16,false,(172537/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [8,2,1,9,31],⟨35,true,(106051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,9⟩)) [11,4,17,1,28],⟨139,true,(120513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,8,9⟩)) [16,4,17,3,28],⟨189,true,(99277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [23,1,13,32,30],⟨36,true,(107809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [32,27,2],⟨135,false,(677097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [13,35,27],⟨16,false,(675339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [11],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [35,2,1,9,37],⟨35,true,(6901/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [20,1,15,5,38],⟨38,true,(29951/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [23,1,13,39,36],⟨36,true,(110487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [26,1,34,41,19,40,29],⟨168,true,(46557/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,24,5,42,1,22,38],⟨68,true,(147081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 9)) [1,26,33,43,4,24,29],⟨168,true,(94653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [39,27,2],⟨135,false,(168183/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [13,41,27],⟨16,false,(672661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [41,2,1,9,46],⟨35,true,(4449/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [23,1,13,47,45],⟨36,true,(27829/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,24,5,44,1,22,38],⟨68,true,(147413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 9)) [1,26,33,49,4,24,29],⟨168,true,(18939/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [47,27,2],⟨135,false,(671923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [13,48,27],⟨16,false,(83979/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [24,13,50],⟨138,true,(56139/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [48,2,1,9,52],⟨35,true,(111477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [20,1,53,5,38],⟨38,true,(150121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [23,1,13,54,51],⟨36,true,(22297/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [53,9,55,18,3,23,27],⟨568,true,(19643/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [54,27,2],⟨135,false,(671671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [13,56,27],⟨16,false,(671663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [56,2,1,9,59],⟨35,true,(111529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [23,1,13,60,58],⟨36,true,(55767/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [60,27,2],⟨135,false,(671619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [13,61,27],⟨16,false,(335807/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [61,2,1,9,63],⟨35,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [23,1,13,64,62],⟨36,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [64,27,2],⟨135,false,(167901/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [13,65,27],⟨16,false,(167901/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [65,2,1,9,67],⟨35,true,(111547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [23,1,13,68,66],⟨36,true,(111547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [68,27,2],⟨135,false,(671601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [13,69,27],⟨16,false,(671601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [69,2,1,9,71],⟨35,true,(27887/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [23,1,13,72,70],⟨36,true,(27887/250000)⟩⟩]

def recordsRootppmpmmp : Array Endpoint := recordsThrough seedsRootppmpmmp stepsRootppmpmmp 44

theorem recordsRootppmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmp) : RecordsHold A recordsRootppmpmmp := by
  have hsigns := signsRootppmpmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmmp_sound S hp) records_empty seedsRootppmpmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmmp stepsRootppmpmmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpmmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmmp stepsRootppmpmmp 44) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpmmp.drop 24).take 20) (by decide +kernel)
  exact h1

def factorsRootppmpmmp : List PhysicalFactor := [
   ⟨.endpoint (1,2,3) true 38,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,8) false 20,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) true 21,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (1,2,5) false 10,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 14,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,5) false 12,[((-279/1000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 13,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 17,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,5) true 72,[((-27887/250000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 73,[((-27887/250000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,5,6) false 9,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 25,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,8) false 57,[((-19643/200000),[]),((-1),[4,7]),(1,[4,11]),(1,[5,6]),((-1),[5,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩]

def polynomialsRootppmpmmp : List Polynomial := factorsRootppmpmmp.map PhysicalFactor.polynomial

theorem factorsRootppmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmp) : ∀ p ∈ polynomialsRootppmpmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpmmp_sound S hp) (signsRootppmpmmp_sound S hp) (recordsRootppmpmmp_sound S hp)
  decide +kernel

def midRootppmpmmp : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(171459/200000)),((45057/200000),(186451/250000)),((53771/250000),(857179/1000000)),((101683/200000),(86261/100000)),((356243/500000),1),((21703/200000),(342487/1000000)),((53073/500000),(227731/500000)),((420209/500000),1)]

def boxRootppmpmmp : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(600433/1000000)),((153713/1000000),(292323/500000)),((318439/1000000),(30557/40000)),((46023/200000),(745679/1000000)),((216033/1000000),(857179/1000000)),((127747/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(328819/1000000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

def cutsRootppmpmmp : List Cut := [
   ⟨0,2,false,(379261/500000)⟩,
   ⟨4,9,true,(127747/250000)⟩,
   ⟨2,6,false,(382001/500000)⟩,
   ⟨5,5,false,(584663/1000000)⟩,
   ⟨13,7,true,(22837/100000)⟩,
   ⟨6,7,false,(186423/250000)⟩,
   ⟨9,5,true,(75517/500000)⟩,
   ⟨10,7,true,(230007/1000000)⟩,
   ⟨15,11,false,(164429/500000)⟩,
   ⟨1,1,false,(34277/40000)⟩,
   ⟨3,4,false,(603059/1000000)⟩,
   ⟨11,5,true,(153683/1000000)⟩,
   ⟨2,6,false,(763983/1000000)⟩,
   ⟨13,7,true,(46011/200000)⟩,
   ⟨12,8,true,(216033/1000000)⟩,
   ⟨14,3,false,(34277/40000)⟩,
   ⟨15,11,false,(328819/1000000)⟩,
   ⟨8,11,true,(108527/1000000)⟩,
   ⟨7,0,false,(876129/1000000)⟩,
   ⟨7,13,true,(840431/1000000)⟩,
   ⟨3,4,false,(300231/500000)⟩,
   ⟨11,5,true,(153693/1000000)⟩,
   ⟨2,6,false,(30557/40000)⟩,
   ⟨5,5,false,(292323/500000)⟩,
   ⟨13,7,true,(46023/200000)⟩,
   ⟨6,7,false,(745679/1000000)⟩,
   ⟨11,5,true,(153713/1000000)⟩,
   ⟨3,4,false,(600433/1000000)⟩]

theorem midRootppmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmp) : midRootppmpmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmp) : boxRootppmpmmp.Holds x := by
  have hb := midRootppmpmmp_sound S hp
  have hf := factorsRootppmpmmp_sound S hp
  have b0 : Box.Holds [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(600433/1000000)),((153713/1000000),(292323/500000)),((318439/1000000),(30557/40000)),((46023/200000),(745679/1000000)),((216033/1000000),(857179/1000000)),((127747/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(328819/1000000)),((53073/500000),(227731/500000)),((840431/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpmmp.drop 0).take 28) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
