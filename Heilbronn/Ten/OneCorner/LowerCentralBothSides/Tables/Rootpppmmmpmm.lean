module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Checks1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Checks2
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Checks3
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Checks4
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Checks5
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Checks6
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Checks7
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm.Checks8

/-! Exact signed and affine deductions for rootpppmmmpmm. -/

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
set_option Elab.async false

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

theorem recordsRootpppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmm) : RecordsHold A recordsRootpppmmmpmm := by
  have hsigns := signsRootpppmmmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmpmm_sound S hp) (ancestorsRootpppmmmpmm_sound S hp) seedsRootpppmmmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 12) :=
    S.run_area hsigns hbase areaRootpppmmmpmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 24) :=
    S.run_area hsigns h0 areaRootpppmmmpmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 36) :=
    S.run_area hsigns h1 areaRootpppmmmpmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 48) :=
    S.run_area hsigns h2 areaRootpppmmmpmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 60) :=
    S.run_area hsigns h3 areaRootpppmmmpmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 72) :=
    S.run_area hsigns h4 areaRootpppmmmpmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 84) :=
    S.run_area hsigns h5 areaRootpppmmmpmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 96) :=
    S.run_area hsigns h6 areaRootpppmmmpmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 108) :=
    S.run_area hsigns h7 areaRootpppmmmpmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 120) :=
    S.run_area hsigns h8 areaRootpppmmmpmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 132) :=
    S.run_area hsigns h9 areaRootpppmmmpmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 144) :=
    S.run_area hsigns h10 areaRootpppmmmpmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 156) :=
    S.run_area hsigns h11 areaRootpppmmmpmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 168) :=
    S.run_area hsigns h12 areaRootpppmmmpmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 180) :=
    S.run_area hsigns h13 areaRootpppmmmpmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 192) :=
    S.run_area hsigns h14 areaRootpppmmmpmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 204) :=
    S.run_area hsigns h15 areaRootpppmmmpmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 216) :=
    S.run_area hsigns h16 areaRootpppmmmpmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 228) :=
    S.run_area hsigns h17 areaRootpppmmmpmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 240) :=
    S.run_area hsigns h18 areaRootpppmmmpmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 252) :=
    S.run_area hsigns h19 areaRootpppmmmpmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 264) :=
    S.run_area hsigns h20 areaRootpppmmmpmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 276) :=
    S.run_area hsigns h21 areaRootpppmmmpmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 288) :=
    S.run_area hsigns h22 areaRootpppmmmpmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 300) :=
    S.run_area hsigns h23 areaRootpppmmmpmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 312) :=
    S.run_area hsigns h24 areaRootpppmmmpmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 324) :=
    S.run_area hsigns h25 areaRootpppmmmpmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 336) :=
    S.run_area hsigns h26 areaRootpppmmmpmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 344) :=
    S.run_area hsigns h27 areaRootpppmmmpmmSlice28
  exact h28

def factorsRootpppmmmpmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,48,22,336,10,339,0,0⟩,[((1653034623/2500000000),[0,6]),((-1885534623/2500000000),[0,8]),((-1885534623/2500000000),[6,9]),((1885534623/2500000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,61,326,32,340,0,1,3⟩,[((-11692223437473/500000000000000),[]),((-93/1000),[0]),((-54463/250000),[0,1]),((428341832661/500000000000),[0,8]),((-147193/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,2,false⟩,61,326,32,340,0,4,8⟩,[((-93/1000),[1,2]),((428341832661/500000000000),[1,9]),((-147193/500000),[1,13])]⟩,
   ⟨.endpoint (1,3,4) true 56,[((-347/500),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,9) true 27,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,5) true 230,[((-157579/500000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,4,9) true 409,[((-51809/125000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,6,9) true 320,[((-145743/500000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,8) true 342,[((-72289/250000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 37,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) false 338,[((-25789/250000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,5,9) false 410,[((-353573/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 11,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,3,5) false 348,[((-100887/250000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,5,6) true 272,[((-39371/125000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 22,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,5,7) true 9,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,48⟩,[((-526064159817/2500000000000),[]),((-671965377/2500000000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),370,0⟩,[((-173423889/1000000000),[]),((-401409/1000000),[0,1]),((1023/1000),[0,8]),((279/1000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,7) true,(0,2,7),(0,6,7),(0,2,6),true,true,true,(1023/1000),7,354⟩,[((-131314977/1000000000),[]),((1023/1000),[1,7]),((-552337/1000000),[1,9]),((279/1000),[6,9]),((-279/1000),[7,8])]⟩]

def polynomialsRootpppmmmpmm : List Polynomial := factorsRootpppmmmpmm.map PhysicalFactor.polynomial

theorem factorsRootpppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmm) : ∀ p ∈ polynomialsRootpppmmmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmmpmm_sound S hp) (signsRootpppmmmpmm_sound S hp) (recordsRootpppmmmpmm_sound S hp)
  decide +kernel

def midRootpppmmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((84271/500000),(117421/200000)),((105749/1000000),(238437/500000)),((121013/250000),(171459/200000)),((37733/200000),(698769/1000000)),((261773/1000000),(31977/50000)),((317247/1000000),(143203/200000)),((356243/500000),1),((105749/1000000),(501827/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootpppmmmpmm : Box := [((528203/1000000),(10997/12500)),((96383/200000),(879439/1000000)),((494297/1000000),(879759/1000000)),((96383/200000),(10993/12500)),((176037/1000000),(586273/1000000)),((105749/1000000),(237393/500000)),((127819/250000),(171459/200000)),((10551/40000),(696761/1000000)),((14923/50000),(626419/1000000)),((170411/500000),(176893/250000)),((356243/500000),1),((105749/1000000),(58449/125000)),((10571/100000),(281963/1000000)),((417837/500000),1)]

def cutsRootpppmmmpmm : List Cut := [
   ⟨6,3,true,(224769/500000)⟩,
   ⟨3,2,true,(93307/200000)⟩,
   ⟨11,3,true,(481731/1000000)⟩,
   ⟨8,8,false,(626419/1000000)⟩,
   ⟨8,11,false,(48807/100000)⟩,
   ⟨7,6,true,(30713/62500)⟩,
   ⟨13,5,false,(119053/250000)⟩,
   ⟨5,4,false,(586467/1000000)⟩,
   ⟨17,1,true,(481731/1000000)⟩,
   ⟨18,7,true,(4623/20000)⟩,
   ⟨19,8,true,(27479/100000)⟩,
   ⟨20,7,true,(1273/5000)⟩,
   ⟨0,9,false,(356633/500000)⟩,
   ⟨1,8,true,(298413/1000000)⟩,
   ⟨2,9,true,(84453/250000)⟩,
   ⟨4,2,true,(467343/1000000)⟩,
   ⟨4,12,false,(140991/500000)⟩,
   ⟨12,2,true,(9883/20000)⟩,
   ⟨11,3,true,(240937/500000)⟩,
   ⟨8,11,false,(233807/500000)⟩,
   ⟨7,6,true,(102093/200000)⟩,
   ⟨9,7,false,(349323/500000)⟩,
   ⟨16,4,true,(43657/250000)⟩,
   ⟨15,9,false,(177059/250000)⟩,
   ⟨14,5,false,(475471/1000000)⟩,
   ⟨10,7,false,(697839/1000000)⟩,
   ⟨17,1,true,(240937/500000)⟩,
   ⟨20,7,true,(131433/500000)⟩,
   ⟨0,9,false,(141591/200000)⟩,
   ⟨1,8,true,(5969/20000)⟩,
   ⟨2,9,true,(34081/100000)⟩,
   ⟨4,12,false,(281963/1000000)⟩,
   ⟨12,2,true,(98853/200000)⟩,
   ⟨8,11,false,(58449/125000)⟩,
   ⟨7,6,true,(255429/500000)⟩,
   ⟨9,7,false,(697183/1000000)⟩,
   ⟨16,4,true,(21993/125000)⟩,
   ⟨15,9,false,(707719/1000000)⟩,
   ⟨5,4,false,(117273/200000)⟩,
   ⟨14,5,false,(118723/250000)⟩,
   ⟨20,7,true,(10551/40000)⟩,
   ⟨2,9,true,(170411/500000)⟩,
   ⟨11,3,true,(481897/1000000)⟩,
   ⟨7,6,true,(7986/15625)⟩,
   ⟨9,7,false,(696791/1000000)⟩,
   ⟨16,4,true,(176003/1000000)⟩,
   ⟨15,9,false,(707583/1000000)⟩,
   ⟨5,4,false,(293143/500000)⟩,
   ⟨14,5,false,(474799/1000000)⟩,
   ⟨17,1,true,(481897/1000000)⟩,
   ⟨12,2,true,(494283/1000000)⟩,
   ⟨11,3,true,(96383/200000)⟩,
   ⟨7,6,true,(511259/1000000)⟩,
   ⟨9,7,false,(696761/1000000)⟩,
   ⟨16,4,true,(176037/1000000)⟩,
   ⟨15,9,false,(176893/250000)⟩,
   ⟨5,4,false,(586273/1000000)⟩,
   ⟨14,5,false,(237393/500000)⟩,
   ⟨17,1,true,(96383/200000)⟩,
   ⟨1,8,true,(14923/50000)⟩,
   ⟨12,2,true,(494297/1000000)⟩,
   ⟨7,6,true,(127819/250000)⟩]

theorem midRootpppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmm) : midRootpppmmmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmm) : boxRootpppmmmpmm.Holds x := by
  have hb := midRootpppmmmpmm_sound S hp
  have hf := factorsRootpppmmmpmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((240937/500000),(879439/1000000)),((9883/20000),(879759/1000000)),((240937/500000),(10993/12500)),((43657/250000),(586467/1000000)),((105749/1000000),(475471/1000000)),((102093/200000),(171459/200000)),((131433/500000),(697839/1000000)),((5969/20000),(626419/1000000)),((34081/100000),(141591/200000)),((356243/500000),1),((105749/1000000),(233807/500000)),((10571/100000),(281963/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(10997/12500)),((96383/200000),(879439/1000000)),((494297/1000000),(879759/1000000)),((96383/200000),(10993/12500)),((176037/1000000),(586273/1000000)),((105749/1000000),(237393/500000)),((127819/250000),(171459/200000)),((10551/40000),(696761/1000000)),((14923/50000),(626419/1000000)),((170411/500000),(176893/250000)),((356243/500000),1),((105749/1000000),(58449/125000)),((10571/100000),(281963/1000000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppmmmpmm.drop 32).take 30) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
