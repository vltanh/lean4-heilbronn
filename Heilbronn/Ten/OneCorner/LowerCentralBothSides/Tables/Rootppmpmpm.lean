module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmp

/-! Exact signed and affine deductions for rootppmpmpm. -/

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

def pathRootppmpmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) true,Bracket.fact (4,5,7) false]

def inputRootppmpmpm : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(171459/200000)),((45057/200000),(186451/250000)),((53771/250000),(857179/1000000)),((101683/200000),(86261/100000)),((356243/500000),1),((21703/200000),(149893/250000)),((53073/500000),(227731/500000)),((420209/500000),1)]

theorem inputRootppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpm) : inputRootppmpmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmpm) (by decide +kernel) hp))) (boxRootppmpmp_sound S (scope_sound (earlier := pathRootppmpmp) (later := pathRootppmpmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmpm : List SignStep := [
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
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (1251958523/1953125000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,1,3,8⟩ (Bracket.fact (5,0,8) true),
   .plucker ⟨5,0,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,0,8) true)]

def tableRootppmpmpm : List SFact := conclusions (initial ++ pathRootppmpmpm) traceRootppmpmpm

theorem signsRootppmpmpm_checked :
    replaySigns inputRootppmpmpm (initial ++ pathRootppmpmpm) traceRootppmpmpm = some tableRootppmpmpm := by decide +kernel

theorem signsRootppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpm) : AllHold (SFact.Holds V) tableRootppmpmpm :=
  S.stage_signs hp (inputRootppmpmpm_sound S hp) signsRootppmpmpm_checked

def seedsRootppmpmpm : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,2,3) true,(9729381/62500000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (0,1,3) false .box,(219037/250000)),
   (.cap (0,3,9) true .box,(120064211/125000000))]

def ancestorsRootppmpmpm : Array Endpoint := #[
   ]

theorem seedsRootppmpmpm_checked :
    (seedsRootppmpmpm.all (fun (b,v) => b.check inputRootppmpmpm tableRootppmpmpm ancestorsRootppmpmpm v)) = true := by decide +kernel

def stepsRootppmpmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [21,4,1],⟨135,false,(172537/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [21,11,5],⟨16,false,(172537/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [5,1,0,6,24],⟨35,true,(106051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [18,0,11,25,23],⟨36,true,(107809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [25,21,1],⟨135,false,(677097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [11,26,21],⟨16,false,(675339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [9],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [26,1,0,6,28],⟨35,true,(6901/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [18,0,11,30,27],⟨36,true,(110487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [30,21,1],⟨135,false,(168183/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [11,31,21],⟨16,false,(672661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [31,1,0,6,33],⟨35,true,(4449/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [18,0,11,34,32],⟨36,true,(27829/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [34,21,1],⟨135,false,(671923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [11,35,21],⟨16,false,(83979/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [35,1,0,6,37],⟨35,true,(111477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [18,0,11,38,36],⟨36,true,(22297/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [38,21,1],⟨135,false,(671671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [11,39,21],⟨16,false,(671663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [39,1,0,6,41],⟨35,true,(111529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [18,0,11,42,40],⟨36,true,(55767/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [42,21,1],⟨135,false,(671619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [11,43,21],⟨16,false,(335807/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [43,1,0,6,45],⟨35,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [18,0,11,46,44],⟨36,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [46,21,1],⟨135,false,(167901/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [11,47,21],⟨16,false,(167901/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [47,1,0,6,49],⟨35,true,(111547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [18,0,11,50,48],⟨36,true,(111547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [17,0,15,2,8,51,22],⟨126,true,(23267/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [50,21,1],⟨135,false,(671601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [11,51,21],⟨16,false,(671601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [51,1,0,6,54],⟨35,true,(27887/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [18,0,11,55,53],⟨36,true,(27887/250000)⟩⟩]

def recordsRootppmpmpm : Array Endpoint := recordsThrough seedsRootppmpmpm stepsRootppmpmpm 34

theorem recordsRootppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpm) : RecordsHold A recordsRootppmpmpm := by
  have hsigns := signsRootppmpmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmpm_sound S hp) records_empty seedsRootppmpmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmpm stepsRootppmpmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmpm stepsRootppmpmpm 34) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpmpm.drop 24).take 10) (by decide +kernel)
  exact h1

def factorsRootppmpmpm : List PhysicalFactor := [
   ⟨.endpoint (1,2,3) true 29,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,8) false 16,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,5,7) false 19,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,5) false 7,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 12,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,5) false 10,[((-279/1000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,4,9) true 14,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 13,[((-279/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,2,8) true 3,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,5) true 55,[((-27887/250000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 56,[((-27887/250000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (5,7,9) true 20,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩]

def polynomialsRootppmpmpm : List Polynomial := factorsRootppmpmpm.map PhysicalFactor.polynomial

theorem factorsRootppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpm) : ∀ p ∈ polynomialsRootppmpmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpmpm_sound S hp) (signsRootppmpmpm_sound S hp) (recordsRootppmpmpm_sound S hp)
  decide +kernel

def midRootppmpmpm : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(171459/200000)),((45057/200000),(186451/250000)),((53771/250000),(857179/1000000)),((101683/200000),(86261/100000)),((356243/500000),1),((21703/200000),(149893/250000)),((53073/500000),(227731/500000)),((420209/500000),1)]

def boxRootppmpmpm : Box := [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(292323/500000)),((318439/1000000),(171459/200000)),((230007/1000000),(84319/125000)),((215691/1000000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)]

def cutsRootppmpmpm : List Cut := [
   ⟨1,11,false,(598951/1000000)⟩,
   ⟨0,2,false,(379261/500000)⟩,
   ⟨7,7,false,(84319/125000)⟩,
   ⟨4,9,true,(127747/250000)⟩,
   ⟨2,8,false,(707951/1000000)⟩,
   ⟨5,5,false,(584663/1000000)⟩,
   ⟨9,5,true,(75517/500000)⟩,
   ⟨10,7,true,(230007/1000000)⟩,
   ⟨1,1,false,(34277/40000)⟩,
   ⟨1,11,false,(2993/5000)⟩,
   ⟨3,4,false,(603059/1000000)⟩,
   ⟨4,9,true,(559039/1000000)⟩,
   ⟨2,8,false,(706361/1000000)⟩,
   ⟨11,8,true,(215691/1000000)⟩,
   ⟨12,3,false,(34277/40000)⟩,
   ⟨8,11,true,(108527/1000000)⟩,
   ⟨6,0,false,(876129/1000000)⟩,
   ⟨6,13,true,(840431/1000000)⟩,
   ⟨4,9,true,(559551/1000000)⟩,
   ⟨2,8,false,(706297/1000000)⟩,
   ⟨5,5,false,(292323/500000)⟩,
   ⟨4,9,true,(139893/250000)⟩]

theorem midRootppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpm) : midRootppmpmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmpm) : boxRootppmpmpm.Holds x := by
  have hb := midRootppmpmpm_sound S hp
  have hf := factorsRootppmpmpm_sound S hp
  have b0 : Box.Holds [((347/500),(876129/1000000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((410067/1000000),(34277/40000)),((53073/500000),(603059/1000000)),((75517/500000),(292323/500000)),((318439/1000000),(171459/200000)),((230007/1000000),(84319/125000)),((215691/1000000),(706297/1000000)),((139893/250000),(86261/100000)),((356243/500000),1),((108527/1000000),(2993/5000)),((53073/500000),(227731/500000)),((840431/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpmpm.drop 0).take 22) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
