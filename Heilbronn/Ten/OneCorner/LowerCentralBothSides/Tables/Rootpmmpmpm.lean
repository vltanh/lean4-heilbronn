module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmmpmpm. -/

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

def pathRootpmmpmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) false]

def inputRootpmmpmpm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpm) : inputRootpmmpmpm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmmpmpm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 3 4 true ⟨(0,2,6),[],4,Bracket.fact (6,0,4) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,5,9),[],3,Bracket.fact (5,9,3) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,6,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmpm : List SFact := conclusions (initial ++ pathRootpmmpmpm) traceRootpmmpmpm

theorem signsRootpmmpmpm_checked :
    replaySigns inputRootpmmpmpm (initial ++ pathRootpmmpmpm) traceRootpmmpmpm = some tableRootpmmpmpm := by decide +kernel

theorem signsRootpmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpm) : AllHold (SFact.Holds V) tableRootpmmpmpm :=
  S.stage_signs hp (inputRootpmmpmpm_sound S hp) signsRootpmmpmpm_checked

def seedsRootpmmpmpm : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000))]

def ancestorsRootpmmpmpm : Array Endpoint := #[
   ]

theorem seedsRootpmmpmpm_checked :
    (seedsRootpmmpmpm.all (fun (b,v) => b.check inputRootpmmpmpm tableRootpmmpmpm ancestorsRootpmmpmpm v)) = true := by decide +kernel

def stepsRootpmmpmpm : List AreaStep := [
   ⟨.ordinary (.relation (.anchorQuad true)) [10],⟨124,false,(721/1000)⟩⟩]

def recordsRootpmmpmpm : Array Endpoint := recordsThrough seedsRootpmmpmpm stepsRootpmmpmpm 1

theorem recordsRootpmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpm) : RecordsHold A recordsRootpmmpmpm := by
  have hsigns := signsRootpmmpmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpm_sound S hp) records_empty seedsRootpmmpmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpm stepsRootpmmpmpm 1) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmpm.drop 0).take 1) (by decide +kernel)
  exact h0

def factorsRootpmmpmpm : List PhysicalFactor := [
   ⟨.endpoint (1,2,4) true 17,[((721/1000),[]),(1,[0,1]),((-1),[0,3]),((-1),[1])]⟩,
   ⟨.endpoint (2,3,4) true 10,[((721/1000),[]),((-1),[1]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 11,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) false 12,[((-93/1000),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (2,7,9) false 14,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 13,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (4,7,9) false 15,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,6) false 8,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 9,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,7) true 3,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 4,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 5,[((-347/500),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 2,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,5) false 6,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,7) true 7,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (5,7,9) true 16,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩]

def polynomialsRootpmmpmpm : List Polynomial := factorsRootpmmpmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpm) : ∀ p ∈ polynomialsRootpmmpmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpm_sound S hp) (signsRootpmmpmpm_sound S hp) (recordsRootpmmpmpm_sound S hp)
  decide +kernel

def midRootpmmpmpm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmmpmpm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(1643/3125)),((109299/1000000),(177177/500000)),((143551/250000),(86563/100000)),((87097/500000),(757871/1000000)),((234771/1000000),(123907/200000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(53623/125000)),((21663/25000),1)]

def cutsRootpmmpmpm : List Cut := [
   ⟨10,11,true,(105749/1000000)⟩,
   ⟨11,1,true,(347/500)⟩,
   ⟨14,12,true,(10571/100000)⟩,
   ⟨2,2,true,(40967/100000)⟩,
   ⟨2,10,true,(209123/250000)⟩,
   ⟨2,11,false,(287919/500000)⟩,
   ⟨1,3,false,(759907/1000000)⟩,
   ⟨0,3,false,(372827/500000)⟩,
   ⟨8,0,false,(34187/40000)⟩,
   ⟨12,5,true,(105749/1000000)⟩,
   ⟨15,4,true,(108813/1000000)⟩,
   ⟨9,9,true,(317247/1000000)⟩,
   ⟨4,8,false,(672629/1000000)⟩,
   ⟨7,7,false,(783389/1000000)⟩,
   ⟨16,4,true,(128809/1000000)⟩,
   ⟨13,4,true,(225913/1000000)⟩,
   ⟨13,5,false,(454067/1000000)⟩,
   ⟨17,8,true,(192117/1000000)⟩,
   ⟨3,6,true,(133687/250000)⟩,
   ⟨5,4,false,(562503/1000000)⟩,
   ⟨19,2,false,(34187/40000)⟩,
   ⟨18,0,true,(347/500)⟩,
   ⟨18,1,false,(34187/40000)⟩,
   ⟨20,2,true,(464367/1000000)⟩,
   ⟨10,11,true,(108813/1000000)⟩,
   ⟨11,13,true,(203001/250000)⟩,
   ⟨14,12,true,(108813/1000000)⟩,
   ⟨2,10,true,(841771/1000000)⟩,
   ⟨2,11,false,(275377/500000)⟩,
   ⟨0,3,false,(146581/200000)⟩,
   ⟨8,0,false,(106373/125000)⟩,
   ⟨8,3,true,(206367/500000)⟩,
   ⟨8,12,false,(53623/125000)⟩,
   ⟨8,13,true,(866323/1000000)⟩,
   ⟨12,5,true,(108813/1000000)⟩,
   ⟨9,9,true,(326439/1000000)⟩,
   ⟨6,9,false,(106373/125000)⟩,
   ⟨4,8,false,(622713/1000000)⟩,
   ⟨7,7,false,(38059/50000)⟩,
   ⟨13,4,true,(7379/31250)⟩,
   ⟨13,5,false,(193879/500000)⟩,
   ⟨17,8,true,(234161/1000000)⟩,
   ⟨3,6,true,(114581/200000)⟩,
   ⟨5,4,false,(105871/200000)⟩,
   ⟨19,2,false,(106373/125000)⟩,
   ⟨18,1,false,(106373/125000)⟩,
   ⟨20,2,true,(232607/500000)⟩,
   ⟨10,11,true,(21857/200000)⟩,
   ⟨14,12,true,(21857/200000)⟩,
   ⟨2,10,true,(421291/500000)⟩,
   ⟨2,11,false,(547063/1000000)⟩,
   ⟨8,0,false,(850871/1000000)⟩,
   ⟨8,3,true,(206603/500000)⟩,
   ⟨8,13,true,(21663/25000)⟩,
   ⟨12,5,true,(21857/200000)⟩,
   ⟨9,9,true,(65571/200000)⟩,
   ⟨6,9,false,(850871/1000000)⟩,
   ⟨4,8,false,(61963/100000)⟩,
   ⟨7,7,false,(757969/1000000)⟩,
   ⟨13,4,true,(237707/1000000)⟩,
   ⟨13,5,false,(357473/1000000)⟩,
   ⟨17,8,true,(117377/500000)⟩,
   ⟨3,6,true,(287083/500000)⟩,
   ⟨5,4,false,(262933/500000)⟩,
   ⟨19,2,false,(850871/1000000)⟩,
   ⟨18,1,false,(850871/1000000)⟩,
   ⟨20,2,true,(465297/1000000)⟩,
   ⟨10,11,true,(109299/1000000)⟩,
   ⟨14,12,true,(109299/1000000)⟩,
   ⟨2,10,true,(842607/1000000)⟩,
   ⟨2,11,false,(10939/20000)⟩,
   ⟨8,3,true,(20661/50000)⟩,
   ⟨12,5,true,(109299/1000000)⟩,
   ⟨9,9,true,(327899/1000000)⟩,
   ⟨4,8,false,(123907/200000)⟩,
   ⟨7,7,false,(757871/1000000)⟩,
   ⟨13,4,true,(47551/200000)⟩,
   ⟨13,5,false,(70889/200000)⟩,
   ⟨17,8,true,(234771/1000000)⟩,
   ⟨3,6,true,(143551/250000)⟩,
   ⟨5,4,false,(1643/3125)⟩,
   ⟨13,5,false,(177177/500000)⟩]

theorem midRootpmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpm) : midRootpmmpmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpm) : boxRootpmmpmpm.Holds x := by
  have hb := midRootpmmpmpm_sound S hp
  have hf := factorsRootpmmpmpm_sound S hp
  have b0 : Box.Holds [((347/500),(106373/125000)),((347/500),(34187/40000)),((464367/1000000),(34187/40000)),((206367/500000),(146581/200000)),((225913/1000000),(562503/1000000)),((105749/1000000),(454067/1000000)),((133687/250000),(86563/100000)),((87097/500000),(783389/1000000)),((192117/1000000),(672629/1000000)),((317247/1000000),(432719/500000)),((841771/1000000),1),((108813/1000000),(275377/500000)),((108813/1000000),(65087/125000)),((203001/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(850871/1000000)),((347/500),(106373/125000)),((232607/500000),(106373/125000)),((206603/500000),(146581/200000)),((237707/1000000),(262933/500000)),((21857/200000),(357473/1000000)),((287083/500000),(86563/100000)),((87097/500000),(757969/1000000)),((117377/500000),(61963/100000)),((65571/200000),(850871/1000000)),((421291/500000),1),((21857/200000),(547063/1000000)),((21857/200000),(53623/125000)),((21663/25000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(1643/3125)),((109299/1000000),(177177/500000)),((143551/250000),(86563/100000)),((87097/500000),(757871/1000000)),((234771/1000000),(123907/200000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(53623/125000)),((21663/25000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmpm.drop 64).take 18) (by decide +kernel)
  exact b2

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
