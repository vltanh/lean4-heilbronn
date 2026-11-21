module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context4
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage7Coordinates

/-! The coordinate refinements of stage 8 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage8Coordinates

open Cover IntervalCertificate SignTrace
open LowerUpperPairSide (physical pointAt cloud)
open OneCorner.Pentagon (triangleCost quadCost σ)
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def initial : Box := [((3197/25000),(332709/500000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((120273/1000000),(527753/1000000)),
    ((255581/1000000),(744239/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage7Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-279/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,7]),
    ((-1),[0,4]),
    ((-1),[6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((1),[2,5,6]),
    ((-1),[1,5,6]),
    ((-93/1000),[2]),
    ((-93/1000),[1])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).1]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6,
    factor7,
    factor8,
    factor9,
    factor10,
    factor11,
    factor12,
    factor13,
    factor14,
    factor15,
    factor16,
    factor17]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    factor5_nonneg S ht hbox hs,
    factor6_nonneg S ht hbox hs,
    factor7_nonneg S ht hbox hs,
    factor8_nonneg S ht hbox hs,
    factor9_nonneg S ht hbox hs,
    factor10_nonneg S ht hbox hs,
    factor11_nonneg S ht hbox hs,
    factor12_nonneg S ht hbox hs,
    factor13_nonneg S ht hbox hs,
    factor14_nonneg S ht hbox hs,
    factor15_nonneg S ht hbox hs,
    factor16_nonneg S ht hbox hs,
    factor17_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨2,0,false,(465447/1000000)⟩,
    ⟨2,4,true,(31991/100000)⟩,
    ⟨2,5,true,(662433/1000000)⟩,
    ⟨3,0,false,(218057/500000)⟩,
    ⟨3,4,true,(160533/500000)⟩,
    ⟨3,6,false,(262231/1000000)⟩,
    ⟨3,7,true,(253517/500000)⟩,
    ⟨6,12,true,(87413/200000)⟩]

def state0 : Box := [((3197/25000),(218057/500000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((160533/500000),(521931/1000000)),
    ((662433/1000000),(1)),
    ((120273/1000000),(262231/1000000)),
    ((253517/500000),(744239/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((87413/200000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,5,true,(11294/15625)⟩,
    ⟨8,3,false,(294531/500000)⟩,
    ⟨8,10,true,(159827/200000)⟩,
    ⟨8,11,true,(827341/1000000)⟩,
    ⟨9,12,true,(75191/125000)⟩,
    ⟨9,13,true,(690361/1000000)⟩,
    ⟨10,8,false,(999113/1000000)⟩,
    ⟨12,5,false,(62123/62500)⟩]

def state1 : Box := [((3197/25000),(218057/500000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(294531/500000)),
    ((160533/500000),(521931/1000000)),
    ((11294/15625),(62123/62500)),
    ((120273/1000000),(262231/1000000)),
    ((253517/500000),(744239/1000000)),
    ((762403/1000000),(999113/1000000)),
    ((3197/25000),(3029/6250)),
    ((159827/200000),(1)),
    ((827341/1000000),(1)),
    ((75191/125000),(210161/250000)),
    ((690361/1000000),(8959/10000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,13,false,(863021/1000000)⟩,
    ⟨14,2,true,(545293/1000000)⟩,
    ⟨15,1,false,(46061/125000)⟩,
    ⟨16,2,false,(159669/200000)⟩,
    ⟨16,9,false,(76907/200000)⟩,
    ⟨17,6,true,(30603/250000)⟩,
    ⟨0,0,true,(134449/1000000)⟩,
    ⟨1,1,true,(541/5000)⟩]

def state2 : Box := [((134449/1000000),(218057/500000)),
    ((541/5000),(46061/125000)),
    ((545293/1000000),(159669/200000)),
    ((416403/1000000),(294531/500000)),
    ((160533/500000),(521931/1000000)),
    ((11294/15625),(62123/62500)),
    ((30603/250000),(262231/1000000)),
    ((253517/500000),(744239/1000000)),
    ((762403/1000000),(999113/1000000)),
    ((3197/25000),(76907/200000)),
    ((159827/200000),(1)),
    ((827341/1000000),(1)),
    ((75191/125000),(210161/250000)),
    ((690361/1000000),(863021/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨2,4,true,(1623/5000)⟩,
    ⟨3,0,false,(86619/200000)⟩,
    ⟨3,4,true,(163133/500000)⟩,
    ⟨3,6,false,(260261/1000000)⟩,
    ⟨3,7,true,(128909/250000)⟩,
    ⟨4,9,true,(67377/500000)⟩,
    ⟨5,2,false,(794143/1000000)⟩,
    ⟨5,8,true,(80719/100000)⟩]

def state3 : Box := [((134449/1000000),(86619/200000)),
    ((541/5000),(46061/125000)),
    ((545293/1000000),(794143/1000000)),
    ((416403/1000000),(294531/500000)),
    ((163133/500000),(521931/1000000)),
    ((11294/15625),(62123/62500)),
    ((30603/250000),(260261/1000000)),
    ((128909/250000),(744239/1000000)),
    ((80719/100000),(999113/1000000)),
    ((67377/500000),(76907/200000)),
    ((159827/200000),(1)),
    ((827341/1000000),(1)),
    ((75191/125000),(210161/250000)),
    ((690361/1000000),(863021/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨5,9,false,(191693/500000)⟩,
    ⟨7,5,true,(14961/20000)⟩,
    ⟨7,7,false,(723647/1000000)⟩,
    ⟨8,3,false,(58589/100000)⟩,
    ⟨8,10,true,(160867/200000)⟩,
    ⟨8,11,true,(830513/1000000)⟩,
    ⟨9,12,true,(321879/500000)⟩,
    ⟨9,13,true,(27699/40000)⟩]

def state4 : Box := [((134449/1000000),(86619/200000)),
    ((541/5000),(46061/125000)),
    ((545293/1000000),(794143/1000000)),
    ((416403/1000000),(58589/100000)),
    ((163133/500000),(521931/1000000)),
    ((14961/20000),(62123/62500)),
    ((30603/250000),(260261/1000000)),
    ((128909/250000),(723647/1000000)),
    ((80719/100000),(999113/1000000)),
    ((67377/500000),(191693/500000)),
    ((160867/200000),(1)),
    ((830513/1000000),(1)),
    ((321879/500000),(210161/250000)),
    ((27699/40000),(863021/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨10,8,false,(494291/500000)⟩,
    ⟨12,5,false,(198101/200000)⟩,
    ⟨13,13,false,(215491/250000)⟩,
    ⟨14,2,true,(547199/1000000)⟩,
    ⟨15,1,false,(365069/1000000)⟩,
    ⟨15,3,true,(417133/1000000)⟩,
    ⟨16,2,false,(396927/500000)⟩,
    ⟨16,9,false,(190251/500000)⟩]

def state5 : Box := [((134449/1000000),(86619/200000)),
    ((541/5000),(365069/1000000)),
    ((547199/1000000),(396927/500000)),
    ((417133/1000000),(58589/100000)),
    ((163133/500000),(521931/1000000)),
    ((14961/20000),(198101/200000)),
    ((30603/250000),(260261/1000000)),
    ((128909/250000),(723647/1000000)),
    ((80719/100000),(494291/500000)),
    ((67377/500000),(190251/500000)),
    ((160867/200000),(1)),
    ((830513/1000000),(1)),
    ((321879/500000),(210161/250000)),
    ((27699/40000),(215491/250000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,6,true,(30881/250000)⟩,
    ⟨0,0,true,(33909/250000)⟩,
    ⟨1,1,true,(27197/250000)⟩,
    ⟨2,4,true,(65273/200000)⟩,
    ⟨3,0,false,(50567/125000)⟩,
    ⟨3,4,true,(169869/500000)⟩,
    ⟨3,6,false,(247467/1000000)⟩,
    ⟨3,7,true,(518387/1000000)⟩]

def state6 : Box := [((33909/250000),(50567/125000)),
    ((27197/250000),(365069/1000000)),
    ((547199/1000000),(396927/500000)),
    ((417133/1000000),(58589/100000)),
    ((169869/500000),(521931/1000000)),
    ((14961/20000),(198101/200000)),
    ((30881/250000),(247467/1000000)),
    ((518387/1000000),(723647/1000000)),
    ((80719/100000),(494291/500000)),
    ((67377/500000),(190251/500000)),
    ((160867/200000),(1)),
    ((830513/1000000),(1)),
    ((321879/500000),(210161/250000)),
    ((27699/40000),(215491/250000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,9,true,(135753/1000000)⟩,
    ⟨5,2,false,(155707/200000)⟩,
    ⟨5,8,true,(810847/1000000)⟩,
    ⟨5,9,false,(11429/31250)⟩,
    ⟨7,5,true,(47383/62500)⟩,
    ⟨7,7,false,(142779/200000)⟩,
    ⟨8,3,false,(577441/1000000)⟩,
    ⟨8,4,false,(130333/250000)⟩]

def state7 : Box := [((33909/250000),(50567/125000)),
    ((27197/250000),(365069/1000000)),
    ((547199/1000000),(155707/200000)),
    ((417133/1000000),(577441/1000000)),
    ((169869/500000),(130333/250000)),
    ((47383/62500),(198101/200000)),
    ((30881/250000),(247467/1000000)),
    ((518387/1000000),(142779/200000)),
    ((810847/1000000),(494291/500000)),
    ((135753/1000000),(11429/31250)),
    ((160867/200000),(1)),
    ((830513/1000000),(1)),
    ((321879/500000),(210161/250000)),
    ((27699/40000),(215491/250000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨8,10,true,(409203/500000)⟩,
    ⟨8,11,true,(209923/250000)⟩,
    ⟨9,12,true,(327829/500000)⟩,
    ⟨9,13,true,(349331/500000)⟩,
    ⟨10,8,false,(15152/15625)⟩,
    ⟨11,12,false,(210111/250000)⟩,
    ⟨12,5,false,(245077/250000)⟩,
    ⟨13,13,false,(859147/1000000)⟩]

def state8 : Box := [((33909/250000),(50567/125000)),
    ((27197/250000),(365069/1000000)),
    ((547199/1000000),(155707/200000)),
    ((417133/1000000),(577441/1000000)),
    ((169869/500000),(130333/250000)),
    ((47383/62500),(245077/250000)),
    ((30881/250000),(247467/1000000)),
    ((518387/1000000),(142779/200000)),
    ((810847/1000000),(15152/15625)),
    ((135753/1000000),(11429/31250)),
    ((409203/500000),(1)),
    ((209923/250000),(1)),
    ((327829/500000),(210111/250000)),
    ((349331/500000),(859147/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨14,2,true,(552891/1000000)⟩,
    ⟨15,1,false,(355779/1000000)⟩,
    ⟨15,3,true,(417409/1000000)⟩,
    ⟨17,1,false,(347039/1000000)⟩,
    ⟨17,6,true,(125687/1000000)⟩,
    ⟨0,0,true,(69429/500000)⟩,
    ⟨1,1,true,(110523/1000000)⟩,
    ⟨3,0,false,(96987/250000)⟩]

def state9 : Box := [((69429/500000),(96987/250000)),
    ((110523/1000000),(347039/1000000)),
    ((552891/1000000),(155707/200000)),
    ((417409/1000000),(577441/1000000)),
    ((169869/500000),(130333/250000)),
    ((47383/62500),(245077/250000)),
    ((125687/1000000),(247467/1000000)),
    ((518387/1000000),(142779/200000)),
    ((810847/1000000),(15152/15625)),
    ((135753/1000000),(11429/31250)),
    ((409203/500000),(1)),
    ((209923/250000),(1)),
    ((327829/500000),(210111/250000)),
    ((349331/500000),(859147/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨3,4,true,(6999/20000)⟩,
    ⟨3,6,false,(24013/100000)⟩,
    ⟨3,7,true,(262429/500000)⟩,
    ⟨4,9,true,(139219/1000000)⟩,
    ⟨5,2,false,(74789/100000)⟩,
    ⟨5,8,true,(410871/500000)⟩,
    ⟨5,9,false,(165171/500000)⟩,
    ⟨7,5,true,(780349/1000000)⟩]

def state10 : Box := [((69429/500000),(96987/250000)),
    ((110523/1000000),(347039/1000000)),
    ((552891/1000000),(74789/100000)),
    ((417409/1000000),(577441/1000000)),
    ((6999/20000),(130333/250000)),
    ((780349/1000000),(245077/250000)),
    ((125687/1000000),(24013/100000)),
    ((262429/500000),(142779/200000)),
    ((410871/500000),(15152/15625)),
    ((139219/1000000),(165171/500000)),
    ((409203/500000),(1)),
    ((209923/250000),(1)),
    ((327829/500000),(210111/250000)),
    ((349331/500000),(859147/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨7,7,false,(691213/1000000)⟩,
    ⟨8,3,false,(570803/1000000)⟩,
    ⟨8,4,false,(104221/200000)⟩,
    ⟨8,10,true,(165769/200000)⟩,
    ⟨8,11,true,(423303/500000)⟩,
    ⟨9,12,true,(83343/125000)⟩,
    ⟨9,13,true,(43967/62500)⟩,
    ⟨10,8,false,(29857/31250)⟩]

def state11 : Box := [((69429/500000),(96987/250000)),
    ((110523/1000000),(347039/1000000)),
    ((552891/1000000),(74789/100000)),
    ((417409/1000000),(570803/1000000)),
    ((6999/20000),(104221/200000)),
    ((780349/1000000),(245077/250000)),
    ((125687/1000000),(24013/100000)),
    ((262429/500000),(691213/1000000)),
    ((410871/500000),(29857/31250)),
    ((139219/1000000),(165171/500000)),
    ((165769/200000),(1)),
    ((423303/500000),(1)),
    ((83343/125000),(210111/250000)),
    ((43967/62500),(859147/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨11,12,false,(840369/1000000)⟩,
    ⟨12,5,false,(486359/500000)⟩,
    ⟨13,13,false,(171387/200000)⟩,
    ⟨14,2,true,(111441/200000)⟩,
    ⟨15,3,true,(418223/1000000)⟩,
    ⟨17,1,false,(20121/62500)⟩,
    ⟨17,6,true,(64383/500000)⟩,
    ⟨0,0,true,(18239/125000)⟩]

def state12 : Box := [((18239/125000),(96987/250000)),
    ((110523/1000000),(20121/62500)),
    ((111441/200000),(74789/100000)),
    ((418223/1000000),(570803/1000000)),
    ((6999/20000),(104221/200000)),
    ((780349/1000000),(486359/500000)),
    ((64383/500000),(24013/100000)),
    ((262429/500000),(691213/1000000)),
    ((410871/500000),(29857/31250)),
    ((139219/1000000),(165171/500000)),
    ((165769/200000),(1)),
    ((423303/500000),(1)),
    ((83343/125000),(840369/1000000)),
    ((43967/62500),(171387/200000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨1,1,true,(112481/1000000)⟩,
    ⟨3,0,false,(352829/1000000)⟩,
    ⟨3,4,true,(37223/100000)⟩,
    ⟨3,6,false,(223817/1000000)⟩,
    ⟨3,7,true,(21417/40000)⟩,
    ⟨4,9,true,(73181/500000)⟩,
    ⟨5,2,false,(720941/1000000)⟩,
    ⟨5,8,true,(104209/125000)⟩]

def state13 : Box := [((18239/125000),(352829/1000000)),
    ((112481/1000000),(20121/62500)),
    ((111441/200000),(720941/1000000)),
    ((418223/1000000),(570803/1000000)),
    ((37223/100000),(104221/200000)),
    ((780349/1000000),(486359/500000)),
    ((64383/500000),(223817/1000000)),
    ((21417/40000),(691213/1000000)),
    ((104209/125000),(29857/31250)),
    ((73181/500000),(165171/500000)),
    ((165769/200000),(1)),
    ((423303/500000),(1)),
    ((83343/125000),(840369/1000000)),
    ((43967/62500),(171387/200000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨5,9,false,(18957/62500)⟩,
    ⟨7,5,true,(808899/1000000)⟩,
    ⟨7,7,false,(133997/200000)⟩,
    ⟨8,3,false,(55557/100000)⟩,
    ⟨8,4,false,(104087/200000)⟩,
    ⟨8,10,true,(170359/200000)⟩,
    ⟨8,11,true,(862653/1000000)⟩,
    ⟨9,12,true,(34323/50000)⟩]

def state14 : Box := [((18239/125000),(352829/1000000)),
    ((112481/1000000),(20121/62500)),
    ((111441/200000),(720941/1000000)),
    ((418223/1000000),(55557/100000)),
    ((37223/100000),(104087/200000)),
    ((808899/1000000),(486359/500000)),
    ((64383/500000),(223817/1000000)),
    ((21417/40000),(133997/200000)),
    ((104209/125000),(29857/31250)),
    ((73181/500000),(18957/62500)),
    ((170359/200000),(1)),
    ((862653/1000000),(1)),
    ((34323/50000),(840369/1000000)),
    ((43967/62500),(171387/200000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨9,13,true,(357151/500000)⟩,
    ⟨10,8,false,(927203/1000000)⟩,
    ⟨11,12,false,(168029/200000)⟩,
    ⟨12,5,false,(955127/1000000)⟩,
    ⟨13,13,false,(851857/1000000)⟩,
    ⟨14,2,true,(567467/1000000)⟩,
    ⟨15,3,true,(83829/200000)⟩,
    ⟨17,1,false,(70957/250000)⟩]

def state15 : Box := [((18239/125000),(352829/1000000)),
    ((112481/1000000),(70957/250000)),
    ((567467/1000000),(720941/1000000)),
    ((83829/200000),(55557/100000)),
    ((37223/100000),(104087/200000)),
    ((808899/1000000),(955127/1000000)),
    ((64383/500000),(223817/1000000)),
    ((21417/40000),(133997/200000)),
    ((104209/125000),(927203/1000000)),
    ((73181/500000),(18957/62500)),
    ((170359/200000),(1)),
    ((862653/1000000),(1)),
    ((34323/50000),(168029/200000)),
    ((357151/500000),(851857/1000000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨17,6,true,(16671/125000)⟩,
    ⟨0,0,true,(38211/250000)⟩,
    ⟨1,1,true,(115919/1000000)⟩,
    ⟨3,0,false,(316007/1000000)⟩,
    ⟨3,4,true,(49789/125000)⟩,
    ⟨3,6,false,(103959/500000)⟩,
    ⟨3,7,true,(109727/200000)⟩,
    ⟨4,9,true,(153713/1000000)⟩]

def state16 : Box := [((38211/250000),(316007/1000000)),
    ((115919/1000000),(70957/250000)),
    ((567467/1000000),(720941/1000000)),
    ((83829/200000),(55557/100000)),
    ((49789/125000),(104087/200000)),
    ((808899/1000000),(955127/1000000)),
    ((16671/125000),(103959/500000)),
    ((109727/200000),(133997/200000)),
    ((104209/125000),(927203/1000000)),
    ((153713/1000000),(18957/62500)),
    ((170359/200000),(1)),
    ((862653/1000000),(1)),
    ((34323/50000),(168029/200000)),
    ((357151/500000),(851857/1000000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨5,2,false,(667933/1000000)⟩,
    ⟨5,3,true,(443341/1000000)⟩,
    ⟨5,8,true,(427267/500000)⟩,
    ⟨5,9,false,(247053/1000000)⟩,
    ⟨7,5,true,(429743/500000)⟩,
    ⟨7,6,false,(186897/1000000)⟩,
    ⟨7,7,false,(625179/1000000)⟩,
    ⟨8,3,false,(107261/200000)⟩]

def state17 : Box := [((38211/250000),(316007/1000000)),
    ((115919/1000000),(70957/250000)),
    ((567467/1000000),(667933/1000000)),
    ((443341/1000000),(107261/200000)),
    ((49789/125000),(104087/200000)),
    ((429743/500000),(955127/1000000)),
    ((16671/125000),(186897/1000000)),
    ((109727/200000),(625179/1000000)),
    ((427267/500000),(927203/1000000)),
    ((153713/1000000),(247053/1000000)),
    ((170359/200000),(1)),
    ((862653/1000000),(1)),
    ((34323/50000),(168029/200000)),
    ((357151/500000),(851857/1000000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨8,4,false,(124699/250000)⟩,
    ⟨8,10,true,(224879/250000)⟩,
    ⟨8,11,true,(226759/250000)⟩,
    ⟨9,12,true,(362753/500000)⟩,
    ⟨9,13,true,(745797/1000000)⟩,
    ⟨10,8,false,(442607/500000)⟩,
    ⟨10,10,false,(479241/500000)⟩,
    ⟨11,12,false,(405187/500000)⟩]

def state18 : Box := [((38211/250000),(316007/1000000)),
    ((115919/1000000),(70957/250000)),
    ((567467/1000000),(667933/1000000)),
    ((443341/1000000),(107261/200000)),
    ((49789/125000),(124699/250000)),
    ((429743/500000),(955127/1000000)),
    ((16671/125000),(186897/1000000)),
    ((109727/200000),(625179/1000000)),
    ((427267/500000),(442607/500000)),
    ((153713/1000000),(247053/1000000)),
    ((224879/250000),(479241/500000)),
    ((226759/250000),(1)),
    ((362753/500000),(405187/500000)),
    ((745797/1000000),(851857/1000000))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨12,5,false,(450041/500000)⟩,
    ⟨12,11,false,(30129/31250)⟩,
    ⟨13,13,false,(813027/1000000)⟩,
    ⟨14,2,true,(602171/1000000)⟩,
    ⟨17,1,false,(192341/1000000)⟩,
    ⟨17,6,true,(73359/500000)⟩]

def state19 : Box := [((38211/250000),(316007/1000000)),
    ((115919/1000000),(192341/1000000)),
    ((602171/1000000),(667933/1000000)),
    ((443341/1000000),(107261/200000)),
    ((49789/125000),(124699/250000)),
    ((429743/500000),(450041/500000)),
    ((73359/500000),(186897/1000000)),
    ((109727/200000),(625179/1000000)),
    ((427267/500000),(442607/500000)),
    ((153713/1000000),(247053/1000000)),
    ((224879/250000),(479241/500000)),
    ((226759/250000),(30129/31250)),
    ((362753/500000),(405187/500000)),
    ((745797/1000000),(813027/1000000))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def final : Box := state19

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context4.given) : Box.Holds initial phys := by
  have hs := Context4.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context3.given := by
    have hc : Context3.given.all (Context4.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage7Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context4.given) : Box.Holds final phys := by
  have hs := Context4.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  have h7 := refineBox_sound h6 hf refine6
  have h8 := refineBox_sound h7 hf refine7
  have h9 := refineBox_sound h8 hf refine8
  have h10 := refineBox_sound h9 hf refine9
  have h11 := refineBox_sound h10 hf refine10
  have h12 := refineBox_sound h11 hf refine11
  have h13 := refineBox_sound h12 hf refine12
  have h14 := refineBox_sound h13 hf refine13
  have h15 := refineBox_sound h14 hf refine14
  have h16 := refineBox_sound h15 hf refine15
  have h17 := refineBox_sound h16 hf refine16
  have h18 := refineBox_sound h17 hf refine17
  have h19 := refineBox_sound h18 hf refine18
  have h20 := refineBox_sound h19 hf refine19
  exact h20

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage8Coordinates
