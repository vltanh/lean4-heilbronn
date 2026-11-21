module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpm

/-! Exact signed and affine deductions for rootpmmpmpmm. -/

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

def pathRootpmmpmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) false,Bracket.fact (4,5,7) false]

def inputRootpmmpmpmm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(1643/3125)),((109299/1000000),(177177/500000)),((143551/250000),(171459/200000)),((37733/200000),(757871/1000000)),((234771/1000000),(123907/200000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(53623/125000)),((21663/25000),1)]

theorem inputRootpmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmm) : inputRootpmmpmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpmm) (by decide +kernel) hp))) (boxRootpmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmpm) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpmm : List SignStep := [
   .box (0,4,5) false (2195281837/100000000000),
   .box (0,4,6) false (-3751310949/200000000000),
   .box (0,5,9) true (-6750908283/125000000000),
   .box (0,6,9) true (-21555589627/125000000000),
   .box (0,7,8) false (62564675557/1000000000000),
   .box (1,3,5) false (-685634721/3125000000),
   .box (1,4,5) false (-5327538753/25000000000),
   .box (1,5,6) true (8832354727/125000000000),
   .box (1,5,8) true (10612150319/500000000000),
   .box (2,3,5) true (-698294133/6250000000),
   .box (2,4,5) true (-1718612097/25000000000),
   .box (2,5,6) false (36700991303/1000000000000),
   .box (2,5,9) false (30703906677/500000000000),
   .box (3,5,9) false (-31703277951/125000000000),
   .box (4,5,6) true (5699957981/62500000000),
   .box (4,5,8) true (-82337849871/500000000000),
   .box (5,6,9) true (1767665477/40000000000),
   .box (5,8,9) true (-60222410247/1000000000000),
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,3,4,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmpmm : List SFact := conclusions (initial ++ pathRootpmmpmpmm) traceRootpmmpmpmm

theorem signsRootpmmpmpmm_checked :
    replaySigns inputRootpmmpmpmm (initial ++ pathRootpmmpmpmm) traceRootpmmpmpmm = some tableRootpmmpmpmm := by decide +kernel

theorem signsRootpmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmm) : AllHold (SFact.Holds V) tableRootpmmpmpmm :=
  S.stage_signs hp (inputRootpmmpmpmm_sound S hp) signsRootpmmpmpmm_checked

def seedsRootpmmpmpmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(161458059/500000000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.floor (0,3,4) true,(75278477949/200000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.floor (1,2,3) true,(499403249687/1000000000000)),
   (.floor (1,2,4) true,(22754622031/50000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.floor (2,3,9) true,(325526016519/1000000000000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,4,9) true [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,5,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (0,1,5) false .box,(1397981053/3125000000)),
   (.cap (0,2,3) true .box,(723981458641/1000000000000)),
   (.cap (0,2,4) true .box,(850871/1000000)),
   (.cap (0,2,9) true .box,(850871/1000000)),
   (.cap (2,3,4) true .box,(27245377969/50000000000)),
   (.cap (2,4,5) true .box,(300111217083/500000000000)),
   (.cap (3,4,5) true .box,(24658687787/40000000000))]

def ancestorsRootpmmpmpmm : Array Endpoint := #[
   ]

theorem seedsRootpmmpmpmm_checked :
    (seedsRootpmmpmpmm.all (fun (b,v) => b.check inputRootpmmpmpmm tableRootpmmpmpmm ancestorsRootpmmpmpmm v)) = true := by decide +kernel

def stepsRootpmmpmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [31,5,9],⟨235,false,(268991/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 5)) [33,22,5],⟨59,false,(478871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 6)) [34,17,19],⟨346,false,(89727/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [4,9,5,8,31],⟨45,true,(68749/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,3,33],⟨235,true,(141463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [20,5,22,4,33],⟨245,true,(118863/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [17,12,19,11,34],⟨126,true,(20363/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [16,27,42,25,36],⟨249,true,(40533/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [0,29,14,10,2,21,33],⟨157,true,(46651/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 4 5)) [4,29,40,23,5,28,35],⟨79,true,(35811/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [9,1,30],⟨135,true,(169823/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [41,5,9],⟨23,true,(327463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [26,15,45],⟨145,true,(139651/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [16],⟨124,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,48,33],⟨235,true,(71477/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [44,5,22,4,33],⟨245,true,(245283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [16,27,52,25,36],⟨249,true,(20409/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 2 3 4 6)) [24,13,19,47,17,49,34],⟨156,true,(30377/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 2 7 9)) [6,25,23,8,46,16,33],⟨347,true,(118603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [51,5,9],⟨23,true,(164477/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,56,33],⟨235,true,(143443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [53,5,22,4,33],⟨245,true,(245407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [16,27,58,25,36],⟨249,true,(163291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [57,5,9],⟨23,true,(329443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,60,33],⟨235,true,(35901/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [61,5,9],⟨23,true,(82401/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,62,33],⟨235,true,(17957/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [63,5,9],⟨23,true,(41207/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,64,33],⟨235,true,(143673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [65,5,9],⟨23,true,(329673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,66,33],⟨235,true,(143679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [67,5,9],⟨23,true,(329679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [17,4,19,68,34],⟨26,true,(21839/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,68,33],⟨235,true,(143681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [59,69,19,7,32],⟨269,true,(109383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [68,28,16,46,8,23,32],⟨379,true,(124143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [70,5,9],⟨23,true,(329681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [18,5,22,73,33],⟨235,true,(71841/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [74,5,9],⟨23,true,(164841/500000)⟩⟩]

def recordsRootpmmpmpmm : Array Endpoint := recordsThrough seedsRootpmmpmpmm stepsRootpmmpmpmm 39

theorem recordsRootpmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmm) : RecordsHold A recordsRootpmmpmpmm := by
  have hsigns := signsRootpmmpmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpmm_sound S hp) records_empty seedsRootpmmpmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpmm stepsRootpmmpmpmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmpmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpmm stepsRootpmmpmpmm 39) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmpmm.drop 24).take 15) (by decide +kernel)
  exact h1

def factorsRootpmmpmpmm : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) false 23,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 22,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (4,5,7) false 26,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 27,[((-279/1000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,6) true 69,[((-21839/125000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 9,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩]

def polynomialsRootpmmpmpmm : List Polynomial := factorsRootpmmpmpmm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmm) : ∀ p ∈ polynomialsRootpmmpmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpmm_sound S hp) (signsRootpmmpmpmm_sound S hp) (recordsRootpmmpmpmm_sound S hp)
  decide +kernel

def midRootpmmpmpmm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(1643/3125)),((109299/1000000),(177177/500000)),((143551/250000),(171459/200000)),((37733/200000),(757871/1000000)),((234771/1000000),(123907/200000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(53623/125000)),((21663/25000),1)]

def boxRootpmmpmpmm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(262371/500000)),((109299/1000000),(22093/62500)),((143551/250000),(171459/200000)),((205333/1000000),(757871/1000000)),((234771/1000000),(593641/1000000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(419669/1000000)),((21663/25000),1)]

def cutsRootpmmpmpmm : List Cut := [
   ⟨3,12,false,(419669/1000000)⟩,
   ⟨4,7,true,(205333/1000000)⟩,
   ⟨0,8,false,(616481/1000000)⟩,
   ⟨2,8,false,(593811/1000000)⟩,
   ⟨1,4,false,(262371/500000)⟩,
   ⟨5,5,false,(22093/62500)⟩,
   ⟨2,8,false,(593641/1000000)⟩]

theorem midRootpmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmm) : midRootpmmpmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmm) : boxRootpmmpmpmm.Holds x := by
  have hb := midRootpmmpmpmm_sound S hp
  have hf := factorsRootpmmpmpmm_sound S hp
  have b0 : Box.Holds [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(262371/500000)),((109299/1000000),(22093/62500)),((143551/250000),(171459/200000)),((205333/1000000),(757871/1000000)),((234771/1000000),(593641/1000000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(419669/1000000)),((21663/25000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpmm.drop 0).take 7) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
