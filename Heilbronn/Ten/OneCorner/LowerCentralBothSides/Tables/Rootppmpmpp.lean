module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmp

/-! Exact signed and affine deductions for rootppmpmpp. -/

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

def pathRootppmpmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) true,Bracket.fact (4,5,7) true]

def inputRootppmpmpp : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(171459/200000)),((45057/200000),(186451/250000)),((53771/250000),(857179/1000000)),((101683/200000),(86261/100000)),((356243/500000),1),((21703/200000),(149893/250000)),((53073/500000),(227731/500000)),((420209/500000),1)]

theorem inputRootppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpp) : inputRootppmpmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpp) (by decide +kernel) hp))) (boxRootppmpmp_sound S (scope_sound (earlier := pathRootppmpmp) (later := pathRootppmpmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmpp : List SignStep := [
   .box (0,6,9) true (36031756973/500000000000),
   .box (1,3,5) false (43197589/500000000),
   .box (1,4,5) false (-773009991/10000000000),
   .box (2,3,5) true (11711956517/200000000000),
   .box (3,5,9) false (3192658441/500000000000),
   .box (4,5,8) true (5063592707/100000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (145488661/250000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,4,6) false)]

def tableRootppmpmpp : List SFact := conclusions (initial ++ pathRootppmpmpp) traceRootppmpmpp

theorem signsRootppmpmpp_checked :
    replaySigns inputRootppmpmpp (initial ++ pathRootppmpmpp) traceRootppmpmpp = some tableRootppmpmpp := by decide +kernel

theorem signsRootppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpp) : AllHold (SFact.Holds V) tableRootppmpmpp :=
  S.stage_signs hp (inputRootppmpmpp_sound S hp) signsRootppmpmpp_checked

def seedsRootppmpmpp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6],(347/500)),
   (.floor (0,1,4) false,(142293249/500000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (3,4,5) true [6,7],(347/500)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [6],(279/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cap (0,1,3) false .box,(219037/250000)),
   (.cap (1,3,4) true .box,(145488661/250000000)),
   (.cap (3,4,5) true .box,(21702682199/31250000000)),
   (.cap (3,5,9) false .box,(5961559253/7812500000))]

def ancestorsRootppmpmpp : Array Endpoint := #[
   ]

theorem seedsRootppmpmpp_checked :
    (seedsRootppmpmpp.all (fun (b,v) => b.check inputRootppmpmpp tableRootppmpmpp ancestorsRootppmpmpp v)) = true := by decide +kernel

def stepsRootppmpmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [24,3,2],⟨135,false,(172537/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [24,8,4],⟨16,false,(172537/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [26,15,21],⟨357,false,(254243/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [30,19,23],⟨356,false,(161243/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [4,2,0,5,29],⟨35,true,(106051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [6,2,7,1,24],⟨145,true,(60119/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [17,0,8,32,28],⟨36,true,(107809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,9⟩)) [16,33,14,10,25],⟨459,true,(3253/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,3,4,9⟩)) [14,11,35,7,27],⟨145,true,(26431/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 1 3 4 5 7)) [21,0,18,1,15,2,26],⟨17,true,(219717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [32,24,2],⟨135,false,(677097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [8,34,24],⟨16,false,(675339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [6],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [34,2,0,5,39],⟨35,true,(6901/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [17,0,8,41,38],⟨36,true,(110487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,9⟩)) [16,36,14,10,25],⟨459,true,(16503/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,3,4,9⟩)) [14,11,43,7,27],⟨145,true,(33213/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [41,24,2],⟨135,false,(168183/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [8,42,24],⟨16,false,(672661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [42,2,0,5,46],⟨35,true,(4449/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [17,0,8,47,45],⟨36,true,(27829/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,9⟩)) [16,44,14,10,25],⟨459,true,(16517/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,3,4,9⟩)) [14,11,49,7,27],⟨145,true,(132893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [47,24,2],⟨135,false,(671923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [8,48,24],⟨16,false,(83979/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [48,2,0,5,52],⟨35,true,(111477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [17,0,8,53,51],⟨36,true,(22297/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,9⟩)) [16,50,14,10,25],⟨459,true,(66071/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,3,4,9⟩)) [14,11,55,7,27],⟨145,true,(26579/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [53,24,2],⟨135,false,(671671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [8,54,24],⟨16,false,(671663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [54,2,0,5,58],⟨35,true,(111529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [17,0,8,59,57],⟨36,true,(55767/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,9⟩)) [16,56,14,10,25],⟨459,true,(132143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [59,24,2],⟨135,false,(671619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [8,60,24],⟨16,false,(335807/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [60,2,0,5,63],⟨35,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [17,0,8,64,62],⟨36,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [64,24,2],⟨135,false,(167901/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [8,65,24],⟨16,false,(167901/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [65,2,0,5,67],⟨35,true,(111547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [17,0,8,68,66],⟨36,true,(111547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [68,24,2],⟨135,false,(671601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [8,69,24],⟨16,false,(671601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [69,2,0,5,71],⟨35,true,(27887/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [17,0,8,72,70],⟨36,true,(27887/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [8,73,24],⟨16,false,(1679/2500)⟩⟩]

def recordsRootppmpmpp : Array Endpoint := recordsThrough seedsRootppmpmpp stepsRootppmpmpp 47

theorem recordsRootppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpp) : RecordsHold A recordsRootppmpmpp := by
  have hsigns := signsRootppmpmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmpp_sound S hp) records_empty seedsRootppmpmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmpp stepsRootppmpmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmpp stepsRootppmpmpp 47) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpmpp.drop 24).take 23) (by decide +kernel)
  exact h1

def factorsRootppmpmpp : List PhysicalFactor := [
   ⟨.endpoint (3,5,6) false 31,[((161243/500000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,2,3) true 40,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,1,6) false 74,[((1679/2500),[]),((-1),[0,6])]⟩,
   ⟨.endpoint (2,3,8) false 13,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,7) true 15,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,5) true 14,[((153/500),[]),((-1),[2,3]),(1,[2,4]),(1,[3,5]),((-1),[4]),((-1),[5])]⟩,
   ⟨.endpoint (3,5,6) false 17,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 20,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 22,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,9) false 61,[((-132143/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,7) true 9,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,7,9) true 12,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,9) true 11,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,1,7) false 37,[((-219717/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) false 5,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩]

def polynomialsRootppmpmpp : List Polynomial := factorsRootppmpmpp.map PhysicalFactor.polynomial

theorem factorsRootppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpp) : ∀ p ∈ polynomialsRootppmpmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpmpp_sound S hp) (signsRootppmpmpp_sound S hp) (recordsRootppmpmpp_sound S hp)
  decide +kernel

def midRootppmpmpp : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(171459/200000)),((45057/200000),(186451/250000)),((53771/250000),(857179/1000000)),((101683/200000),(86261/100000)),((356243/500000),1),((21703/200000),(149893/250000)),((53073/500000),(227731/500000)),((420209/500000),1)]

def boxRootppmpmpp : Box := [((869809/1000000),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(373599/1000000)),((410067/1000000),(20611/50000)),((53073/500000),(2673/25000)),((2286/15625),(18391/125000)),((318439/1000000),(193031/250000)),((75973/250000),(169227/250000)),((31347/125000),(725029/1000000)),((601883/1000000),(428957/500000)),((356243/500000),1),((21703/200000),(236713/500000)),((683/6250),(257431/1000000)),((434201/500000),1)]

def cutsRootppmpmpp : List Cut := [
   ⟨3,11,false,(598951/1000000)⟩,
   ⟨1,2,false,(379261/500000)⟩,
   ⟨5,2,false,(373599/1000000)⟩,
   ⟨5,3,false,(20611/50000)⟩,
   ⟨5,4,false,(2673/25000)⟩,
   ⟨5,5,false,(18391/125000)⟩,
   ⟨9,12,false,(257431/1000000)⟩,
   ⟨12,12,true,(683/6250)⟩,
   ⟨14,0,true,(869809/1000000)⟩,
   ⟨7,11,false,(236713/500000)⟩,
   ⟨2,6,false,(193031/250000)⟩,
   ⟨4,8,false,(725029/1000000)⟩,
   ⟨8,9,false,(428957/500000)⟩,
   ⟨11,13,true,(434201/500000)⟩,
   ⟨13,8,true,(31347/125000)⟩,
   ⟨6,7,true,(75973/250000)⟩,
   ⟨0,7,false,(169227/250000)⟩,
   ⟨10,9,true,(601883/1000000)⟩]

theorem midRootppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpp) : midRootppmpmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpp) : boxRootppmpmpp.Holds x := by
  have hb := midRootppmpmpp_sound S hp
  have hf := factorsRootppmpmpp_sound S hp
  have b0 : Box.Holds [((869809/1000000),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(373599/1000000)),((410067/1000000),(20611/50000)),((53073/500000),(2673/25000)),((2286/15625),(18391/125000)),((318439/1000000),(193031/250000)),((75973/250000),(169227/250000)),((31347/125000),(725029/1000000)),((601883/1000000),(428957/500000)),((356243/500000),1),((21703/200000),(236713/500000)),((683/6250),(257431/1000000)),((434201/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpmpp.drop 0).take 18) (by decide +kernel)
  exact b0

theorem terminalRootppmpmpp_checked : emptyBox polynomialsRootppmpmpp[15]! boxRootppmpmpp = true := by decide +kernel

theorem caseRootppmpmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpmpp) : False :=
  by
  apply emptyBox_sound terminalRootppmpmpp_checked (boxRootppmpmpp_sound S hp)
  apply factorsRootppmpmpp_sound S hp
  exact List.getElem_mem (l := polynomialsRootppmpmpp) (n := 15) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
