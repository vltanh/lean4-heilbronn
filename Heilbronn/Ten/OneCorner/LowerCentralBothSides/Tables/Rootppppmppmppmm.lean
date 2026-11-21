module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmppm

/-! Exact signed and affine deductions for rootppppmppmppmm. -/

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

def pathRootppppmppmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) false,Bracket.fact (6,8,9) false]

def inputRootppppmppmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(307829/500000)),((2141/15625),(599997/1000000)),((92959/250000),(171459/200000)),((115743/500000),(63941/100000)),((271839/1000000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmm) : inputRootppppmppmppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmm) (by decide +kernel) hp))) (boxRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmppmm : List SignStep := [
   .box (0,6,9) true (-4876680011/250000000000),
   .box (0,7,8) false (2660916517/125000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (12843022311/500000000000),
   .box (4,5,8) true (20278688263/250000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmppmm : List SFact := conclusions (initial ++ pathRootppppmppmppmm) traceRootppppmppmppmm

theorem signsRootppppmppmppmm_checked :
    replaySigns inputRootppppmppmppmm (initial ++ pathRootppppmppmppmm) traceRootppppmppmppmm = some tableRootppppmppmppmm := by decide +kernel

theorem signsRootppppmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmm) : AllHold (SFact.Holds V) tableRootppppmppmppmm :=
  S.stage_signs hp (inputRootppppmppmppmm_sound S hp) signsRootppppmppmppmm_checked

def seedsRootppppmppmppmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 2,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(761/2500)⟩ 3,(761/2500)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 5,(123477/1000000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨357,true,(131193/1000000)⟩ 6,(131193/1000000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (1,4,9) true .box,(36504349281/100000000000)),
   (.cap (3,4,5) true .box,(11076604941/15625000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000))]

def ancestorsRootppppmppmppmm : Array Endpoint := #[
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppppmppmppm 85,
   recordAt recordsGlobalFinal 136,
   recordAt recordsGlobalFinal 132,
   recordAt recordsRootppppmppmppm 31]

theorem seedsRootppppmppmppmm_checked :
    (seedsRootppppmppmppmm.all (fun (b,v) => b.check inputRootppppmppmppmm tableRootppppmppmppmm ancestorsRootppppmppmppmm v)) = true := by decide +kernel

theorem ancestorsRootppppmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmm) : RecordsHold A ancestorsRootppppmppmppmm := by
  intro i hi
  have h : i < 7 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmm) (by decide +kernel) hp)) 85
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmm) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmm) (by decide +kernel) hp)) 31

def stepsRootppppmppmppmm : List AreaStep := [
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [30,27,24,22,11,13,14],⟨179,true,(12071/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [31,28,26,25,15,20,21],⟨256,true,(123951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [16,33,23],⟨235,true,(309951/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [31,28,26,25,34,20,21],⟨256,true,(62331/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [16,35,23],⟨235,true,(155331/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [31,28,26,25,36,20,21],⟨256,true,(124753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [16,37,23],⟨235,true,(310753/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [31,28,26,25,38,20,21],⟨256,true,(31191/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [16,39,23],⟨235,true,(77691/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [31,28,26,25,40,20,21],⟨256,true,(62383/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [16,41,23],⟨235,true,(155383/500000)⟩⟩]

def recordsRootppppmppmppmm : Array Endpoint := recordsThrough seedsRootppppmppmppmm stepsRootppppmppmppmm 11

theorem recordsRootppppmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmm) : RecordsHold A recordsRootppppmppmppmm := by
  have hsigns := signsRootppppmppmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmppmm_sound S hp) (ancestorsRootppppmppmppmm_sound S hp) seedsRootppppmppmppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmppmm stepsRootppppmppmppmm 11) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmppmm.drop 0).take 11) (by decide +kernel)
  exact h0

def factorsRootppppmppmppmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(3,4,5),7,0,1,true⟩,30,27,24,22,0,1,2⟩,[((-142300795347/3906250000000),[]),((-93/1000),[0]),((-131193/1000000),[0,3]),((-93/1000),[0,4]),((11076604941/15625000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,9,8),6,0,2,false⟩,31,28,25,26,4,7,6⟩,[((-20820857380491/500000000000000),[]),((-93/1000),[1,2]),((363380186887/500000000000),[1,7]),((-93/1000),[1,11]),((-93/1000),[1,13])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,7) true 17,[((-279/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 18,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,5) true 42,[((-155383/500000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,4,8) false 19,[((-60101/500000),[]),((-1),[1]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (3,4,7) true 22,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (4,5,7) true 27,[((-93/1000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,5) false 9,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 10,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,7) false 12,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,7,9) true 32,[((-12071/125000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,9) true 14,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) false 8,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (6,8,9) false 28,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (9,1,5,7,4) true false (.original (.scalar 29)),[((1023/1000),[0,3]),((-1023/1000),[0,8]),((-36504349281/100000000000),[3,9]),((-65795650719/100000000000),[3,13]),((36504349281/100000000000),[8]),((65795650719/100000000000),[8,13]),((-65795650719/100000000000),[9,12]),((65795650719/100000000000),[12])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6,7] false) true,[((32/125),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩]

def polynomialsRootppppmppmppmm : List Polynomial := factorsRootppppmppmppmm.map PhysicalFactor.polynomial

theorem factorsRootppppmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmm) : ∀ p ∈ polynomialsRootppppmppmppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmppmm_sound S hp) (signsRootppppmppmppmm_sound S hp) (recordsRootppppmppmppmm_sound S hp)
  decide +kernel

def midRootppppmppmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(307829/500000)),((2141/15625),(599997/1000000)),((92959/250000),(171459/200000)),((115743/500000),(63941/100000)),((271839/1000000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(304211/500000)),((68619/500000),(599997/1000000)),((396271/1000000),(171459/200000)),((29153/125000),(63941/100000)),((272529/1000000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)]

def cutsRootppppmppmppmm : List Cut := [
   ⟨19,6,true,(396271/1000000)⟩,
   ⟨5,4,false,(304211/500000)⟩,
   ⟨26,11,false,(17831/62500)⟩,
   ⟨26,12,false,(57053/200000)⟩,
   ⟨0,8,true,(272529/1000000)⟩,
   ⟨1,7,true,(29153/125000)⟩,
   ⟨18,5,true,(68619/500000)⟩]

theorem midRootppppmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmm) : midRootppppmppmppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmm) : boxRootppppmppmppmm.Holds x := by
  have hb := midRootppppmppmppmm_sound S hp
  have hf := factorsRootppppmppmppmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(304211/500000)),((68619/500000),(599997/1000000)),((396271/1000000),(171459/200000)),((29153/125000),(63941/100000)),((272529/1000000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmppmm.drop 0).take 7) (by decide +kernel)
  exact b0

def combinationRootppppmppmppmm : Combination := ⟨[.coordinate 5 true,.physical 21,.coordinate 11 true,.coordinate 13 true,.coordinate 9 false,.coordinate 12 false,.coordinate 0 true,.coordinate 4 true,.physical 22,.coordinate 0 false,.physical 20,.coordinate 8 false,.coordinate 13 false,.coordinate 2 true,.coordinate 3 true,.coordinate 10 false,.coordinate 9 true,.coordinate 12 true,.coordinate 8 true,.coordinate 2 false,.coordinate 3 false,.coordinate 10 true,.coordinate 1 false,.coordinate 5 false,.coordinate 11 false,.physical 14,.physical 16,.physical 4,.physical 6,.physical 15,.physical 13,.physical 17,.physical 9,.physical 7,.physical 12,.physical 11,.physical 3,.physical 10,.coordinate 1 true,.coordinate 4 false,.physical 8,.physical 24,.physical 25,.physical 26,.physical 2,.physical 23],
   [(4,[0,1]),
    (42,[1,2]),
    (2,[1,3]),
    (8,[1,4]),
    (3,[1,5]),
    (4,[6,7,8]),
    (7,[6,9,10]),
    (1,[6,11,12]),
    (5,[12,13,14]),
    (1,[0,13,15]),
    (3,[13,15,16]),
    (22,[9,13,17]),
    (5,[8,13,15]),
    (16,[8,10,13]),
    (2,[7,12,14]),
    (1,[0,12,14]),
    (5,[1,2,14]),
    (1,[0,4,7]),
    (6,[7,8,18]),
    (2,[7,12,19]),
    (2,[4,7,20]),
    (2,[7,11,12]),
    (1,[4,7,8]),
    (2,[7,8,12]),
    (1,[0,0,20]),
    (3,[0,12,21]),
    (8,[0,9,17]),
    (2,[0,11,17]),
    (3,[0,4,17]),
    (7,[0,3,10]),
    (4,[0,9,15]),
    (6,[0,20,22]),
    (1,[0,4,20]),
    (1,[0,11,23]),
    (10,[0,4,10]),
    (2,[0,5,10]),
    (2,[0,1,5]),
    (1,[2,18,22]),
    (1,[8,18,20]),
    (1,[12,15,18]),
    (12,[8,12,18]),
    (10,[1,8,18]),
    (3,[2,16,22]),
    (2,[9,16,17]),
    (13,[8,10,16]),
    (33,[9,17,21]),
    (5,[3,12,21]),
    (4,[8,21,23]),
    (3,[8,8,21]),
    (19,[2,17,20]),
    (1,[2,11,17]),
    (4,[2,4,17]),
    (26,[2,8,17]),
    (19,[2,3,22]),
    (11,[2,3,15]),
    (22,[2,9,22]),
    (3,[2,22,23]),
    (10,[2,15,19]),
    (52,[9,9,17]),
    (6,[9,17,20]),
    (12,[9,12,17]),
    (1,[9,10,17]),
    (6,[3,9,10]),
    (8,[3,4,22]),
    (1,[3,4,20]),
    (12,[3,12,20]),
    (3,[3,11,23]),
    (4,[3,4,15]),
    (1,[3,10,15]),
    (1,[1,3,15]),
    (11,[3,10,24]),
    (2,[9,9,15]),
    (1,[9,15,22]),
    (1,[9,11,15]),
    (5,[8,9,10]),
    (6,[4,19,22]),
    (1,[4,15,19]),
    (1,[10,15,19]),
    (16,[10,19,24]),
    (2,[8,12,20]),
    (6,[5,8,23]),
    (12,[8,10,23]),
    (9,[8,8,11]),
    (7,[12,12,15]),
    (1,[1,8,15]),
    (56,[10,24,24]),
    (12,[5,10,24]),
    (12,[8,10,24]),
    (30,[8,10,12]),
    (34,[25]),
    (23,[13,25]),
    (5,[14,25]),
    (1,[18,25]),
    (4,[16,25]),
    (38,[9,25]),
    (3,[23,25]),
    (57,[24,25]),
    (12,[5,25]),
    (8,[12,25]),
    (26,[13,26]),
    (23,[14,26]),
    (11,[0,26]),
    (3,[18,26]),
    (14,[16,26]),
    (4,[21,26]),
    (66,[9,26]),
    (100,[24,26]),
    (12,[12,26]),
    (12,[0,27]),
    (26,[3,27]),
    (10,[19,27]),
    (6,[8,27]),
    (17,[8,28]),
    (5,[10,29]),
    (5,[1,29]),
    (9,[30]),
    (12,[6,30]),
    (3,[14,30]),
    (3,[11,30]),
    (11,[4,30]),
    (4,[8,30]),
    (3,[4,31]),
    (6,[12,31]),
    (2,[16,32]),
    (7,[3,32]),
    (2,[9,33]),
    (9,[19,33]),
    (10,[23,33]),
    (8,[0,34]),
    (1,[10,34]),
    (1,[1,34]),
    (2,[7,35]),
    (6,[12,35]),
    (1,[1,35]),
    (4,[12,36]),
    (10,[37,38]),
    (3,[0,37]),
    (1,[21,37]),
    (4,[3,37]),
    (6,[37,39]),
    (12,[40]),
    (1,[0,40]),
    (1,[17,40]),
    (11,[3,40]),
    (5,[9,40]),
    (1,[19,40]),
    (29,[21,41]),
    (2,[9,41]),
    (1,[19,41]),
    (31,[20,41]),
    (5,[42]),
    (1,[2,42]),
    (13,[3,42]),
    (13,[19,42]),
    (12,[23,42]),
    (5,[8,42]),
    (26,[43]),
    (26,[13,43]),
    (31,[14,43]),
    (1,[18,43]),
    (4,[16,43]),
    (1,[9,43]),
    (3,[23,43]),
    (11,[24,43]),
    (12,[12,43]),
    (7,[0,44]),
    (28,[3,44]),
    (3,[19,44]),
    (10,[4,44]),
    (12,[8,44]),
    (1,[7,45])]⟩

theorem terminalRootppppmppmppmm_checked : combinationRootppppmppmppmm.check polynomialsRootppppmppmppmm boxRootppppmppmppmm = true := by decide +kernel

theorem caseRootppppmppmppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmppmm) : False :=
  Combination.false_of_check (boxRootppppmppmppmm_sound S hp) (factorsRootppppmppmppmm_sound S hp) terminalRootppppmppmppmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
