module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context41
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage95Coordinates

/-! The coordinate refinements of stage 114 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage114Coordinates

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

def initial : Box := [((3197/25000),(41107/62500)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((71019/500000),(310301/500000)),
    ((72117/500000),(54013/100000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage95Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-279/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-279/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[7]),
    ((1),[1,7]),
    ((1),[3,6]),
    ((-1),[1,3]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor15 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context41.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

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
    (hs : AllHold (SFact.Holds W) Context41.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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

def cuts0 : List Cut := [⟨5,1,false,(214087/500000)⟩,
    ⟨6,1,false,(348787/1000000)⟩,
    ⟨6,3,true,(8633/20000)⟩,
    ⟨6,6,true,(429239/1000000)⟩,
    ⟨6,7,false,(291543/1000000)⟩,
    ⟨8,2,true,(610259/1000000)⟩,
    ⟨9,4,false,(254553/500000)⟩,
    ⟨9,10,true,(59753/100000)⟩]

def state0 : Box := [((3197/25000),(41107/62500)),
    ((26659/250000),(348787/1000000)),
    ((610259/1000000),(6671/8000)),
    ((8633/20000),(343849/500000)),
    ((26659/250000),(254553/500000)),
    ((324991/500000),(1)),
    ((429239/1000000),(310301/500000)),
    ((72117/500000),(291543/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((59753/100000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨9,11,true,(46497/62500)⟩,
    ⟨10,12,true,(433897/1000000)⟩,
    ⟨10,13,true,(637131/1000000)⟩,
    ⟨12,12,false,(836369/1000000)⟩,
    ⟨16,9,false,(224539/500000)⟩,
    ⟨17,0,false,(446611/1000000)⟩,
    ⟨3,9,true,(34391/200000)⟩,
    ⟨7,2,false,(409839/500000)⟩]

def state1 : Box := [((3197/25000),(446611/1000000)),
    ((26659/250000),(348787/1000000)),
    ((610259/1000000),(409839/500000)),
    ((8633/20000),(343849/500000)),
    ((26659/250000),(254553/500000)),
    ((324991/500000),(1)),
    ((429239/1000000),(310301/500000)),
    ((72117/500000),(291543/1000000)),
    ((762403/1000000),(1)),
    ((34391/200000),(224539/500000)),
    ((59753/100000),(1)),
    ((46497/62500),(1)),
    ((433897/1000000),(836369/1000000)),
    ((637131/1000000),(8959/10000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨7,8,true,(168589/200000)⟩,
    ⟨8,6,false,(608453/1000000)⟩,
    ⟨10,13,true,(639851/1000000)⟩,
    ⟨11,10,false,(985607/1000000)⟩,
    ⟨12,12,false,(103887/125000)⟩,
    ⟨14,13,false,(178839/200000)⟩,
    ⟨15,5,true,(16531/25000)⟩,
    ⟨17,0,false,(439711/1000000)⟩]

def state2 : Box := [((3197/25000),(439711/1000000)),
    ((26659/250000),(348787/1000000)),
    ((610259/1000000),(409839/500000)),
    ((8633/20000),(343849/500000)),
    ((26659/250000),(254553/500000)),
    ((16531/25000),(1)),
    ((429239/1000000),(608453/1000000)),
    ((72117/500000),(291543/1000000)),
    ((168589/200000),(1)),
    ((34391/200000),(224539/500000)),
    ((59753/100000),(985607/1000000)),
    ((46497/62500),(1)),
    ((433897/1000000),(103887/125000)),
    ((639851/1000000),(178839/200000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨17,7,true,(36683/250000)⟩,
    ⟨0,0,true,(130427/1000000)⟩,
    ⟨1,1,true,(106949/1000000)⟩,
    ⟨2,7,true,(147069/1000000)⟩,
    ⟨3,9,true,(88181/500000)⟩,
    ⟨4,4,true,(106949/1000000)⟩,
    ⟨6,1,false,(164959/500000)⟩,
    ⟨6,3,true,(223667/500000)⟩]

def state3 : Box := [((130427/1000000),(439711/1000000)),
    ((106949/1000000),(164959/500000)),
    ((610259/1000000),(409839/500000)),
    ((223667/500000),(343849/500000)),
    ((106949/1000000),(254553/500000)),
    ((16531/25000),(1)),
    ((429239/1000000),(608453/1000000)),
    ((147069/1000000),(291543/1000000)),
    ((168589/200000),(1)),
    ((88181/500000),(224539/500000)),
    ((59753/100000),(985607/1000000)),
    ((46497/62500),(1)),
    ((433897/1000000),(103887/125000)),
    ((639851/1000000),(178839/200000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(433167/1000000)⟩,
    ⟨6,7,false,(282049/1000000)⟩,
    ⟨7,2,false,(204531/250000)⟩,
    ⟨7,8,true,(422721/500000)⟩,
    ⟨8,2,true,(154223/250000)⟩,
    ⟨8,6,false,(151201/250000)⟩,
    ⟨9,3,false,(682471/1000000)⟩,
    ⟨9,4,false,(240391/500000)⟩]

def state4 : Box := [((130427/1000000),(439711/1000000)),
    ((106949/1000000),(164959/500000)),
    ((154223/250000),(204531/250000)),
    ((223667/500000),(682471/1000000)),
    ((106949/1000000),(240391/500000)),
    ((16531/25000),(1)),
    ((433167/1000000),(151201/250000)),
    ((147069/1000000),(282049/1000000)),
    ((422721/500000),(1)),
    ((88181/500000),(224539/500000)),
    ((59753/100000),(985607/1000000)),
    ((46497/62500),(1)),
    ((433897/1000000),(103887/125000)),
    ((639851/1000000),(178839/200000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨9,10,true,(305887/500000)⟩,
    ⟨9,11,true,(768653/1000000)⟩,
    ⟨10,12,true,(223097/500000)⟩,
    ⟨10,13,true,(655997/1000000)⟩,
    ⟨11,10,false,(972023/1000000)⟩,
    ⟨12,12,false,(410581/500000)⟩,
    ⟨14,13,false,(178499/200000)⟩,
    ⟨15,5,true,(20703/31250)⟩]

def state5 : Box := [((130427/1000000),(439711/1000000)),
    ((106949/1000000),(164959/500000)),
    ((154223/250000),(204531/250000)),
    ((223667/500000),(682471/1000000)),
    ((106949/1000000),(240391/500000)),
    ((20703/31250),(1)),
    ((433167/1000000),(151201/250000)),
    ((147069/1000000),(282049/1000000)),
    ((422721/500000),(1)),
    ((88181/500000),(224539/500000)),
    ((305887/500000),(972023/1000000)),
    ((768653/1000000),(1)),
    ((223097/500000),(410581/500000)),
    ((655997/1000000),(178499/200000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨16,2,false,(408123/500000)⟩,
    ⟨16,9,false,(10993/25000)⟩,
    ⟨17,0,false,(424543/1000000)⟩,
    ⟨17,7,true,(74057/500000)⟩,
    ⟨0,0,true,(26223/200000)⟩,
    ⟨1,1,true,(107033/1000000)⟩,
    ⟨3,9,true,(188613/1000000)⟩,
    ⟨4,4,true,(107033/1000000)⟩]

def state6 : Box := [((26223/200000),(424543/1000000)),
    ((107033/1000000),(164959/500000)),
    ((154223/250000),(408123/500000)),
    ((223667/500000),(682471/1000000)),
    ((107033/1000000),(240391/500000)),
    ((20703/31250),(1)),
    ((433167/1000000),(151201/250000)),
    ((74057/500000),(282049/1000000)),
    ((422721/500000),(1)),
    ((188613/1000000),(10993/25000)),
    ((305887/500000),(972023/1000000)),
    ((768653/1000000),(1)),
    ((223097/500000),(410581/500000)),
    ((655997/1000000),(178499/200000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨6,1,false,(160611/500000)⟩,
    ⟨6,3,true,(452539/1000000)⟩,
    ⟨6,6,true,(437099/1000000)⟩,
    ⟨6,7,false,(138143/500000)⟩,
    ⟨7,2,false,(811687/1000000)⟩,
    ⟨7,8,true,(5369/6250)⟩,
    ⟨8,2,true,(124453/200000)⟩,
    ⟨8,6,false,(119693/200000)⟩]

def state7 : Box := [((26223/200000),(424543/1000000)),
    ((107033/1000000),(160611/500000)),
    ((124453/200000),(811687/1000000)),
    ((452539/1000000),(682471/1000000)),
    ((107033/1000000),(240391/500000)),
    ((20703/31250),(1)),
    ((437099/1000000),(119693/200000)),
    ((74057/500000),(138143/500000)),
    ((5369/6250),(1)),
    ((188613/1000000),(10993/25000)),
    ((305887/500000),(972023/1000000)),
    ((768653/1000000),(1)),
    ((223097/500000),(410581/500000)),
    ((655997/1000000),(178499/200000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨9,3,false,(677453/1000000)⟩,
    ⟨9,4,false,(231199/500000)⟩,
    ⟨9,10,true,(308329/500000)⟩,
    ⟨9,11,true,(195533/250000)⟩,
    ⟨10,12,true,(22613/50000)⟩,
    ⟨10,13,true,(83291/125000)⟩,
    ⟨11,10,false,(470011/500000)⟩,
    ⟨12,12,false,(806703/1000000)⟩]

def state8 : Box := [((26223/200000),(424543/1000000)),
    ((107033/1000000),(160611/500000)),
    ((124453/200000),(811687/1000000)),
    ((452539/1000000),(677453/1000000)),
    ((107033/1000000),(231199/500000)),
    ((20703/31250),(1)),
    ((437099/1000000),(119693/200000)),
    ((74057/500000),(138143/500000)),
    ((5369/6250),(1)),
    ((188613/1000000),(10993/25000)),
    ((308329/500000),(470011/500000)),
    ((195533/250000),(1)),
    ((22613/50000),(806703/1000000)),
    ((83291/125000),(178499/200000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨14,13,false,(444177/500000)⟩,
    ⟨15,5,true,(2671/4000)⟩,
    ⟨16,2,false,(404877/500000)⟩,
    ⟨16,9,false,(431249/1000000)⟩,
    ⟨17,0,false,(206369/500000)⟩,
    ⟨17,7,true,(149511/1000000)⟩,
    ⟨0,0,true,(66171/500000)⟩,
    ⟨1,1,true,(21437/200000)⟩]

def state9 : Box := [((66171/500000),(206369/500000)),
    ((21437/200000),(160611/500000)),
    ((124453/200000),(404877/500000)),
    ((452539/1000000),(677453/1000000)),
    ((107033/1000000),(231199/500000)),
    ((2671/4000),(1)),
    ((437099/1000000),(119693/200000)),
    ((149511/1000000),(138143/500000)),
    ((5369/6250),(1)),
    ((188613/1000000),(431249/1000000)),
    ((308329/500000),(470011/500000)),
    ((195533/250000),(1)),
    ((22613/50000),(806703/1000000)),
    ((83291/125000),(444177/500000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨3,9,true,(24727/125000)⟩,
    ⟨4,4,true,(21437/200000)⟩,
    ⟨6,1,false,(308597/1000000)⟩,
    ⟨6,3,true,(461011/1000000)⟩,
    ⟨6,6,true,(13797/31250)⟩,
    ⟨6,7,false,(268611/1000000)⟩,
    ⟨7,2,false,(100763/125000)⟩,
    ⟨7,8,true,(434921/500000)⟩]

def state10 : Box := [((66171/500000),(206369/500000)),
    ((21437/200000),(308597/1000000)),
    ((124453/200000),(100763/125000)),
    ((461011/1000000),(677453/1000000)),
    ((21437/200000),(231199/500000)),
    ((2671/4000),(1)),
    ((13797/31250),(119693/200000)),
    ((149511/1000000),(268611/1000000)),
    ((434921/500000),(1)),
    ((24727/125000),(431249/1000000)),
    ((308329/500000),(470011/500000)),
    ((195533/250000),(1)),
    ((22613/50000),(806703/1000000)),
    ((83291/125000),(444177/500000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨8,2,true,(314233/500000)⟩,
    ⟨8,6,false,(592583/1000000)⟩,
    ⟨9,3,false,(665001/1000000)⟩,
    ⟨9,4,false,(422387/1000000)⟩,
    ⟨9,10,true,(31241/50000)⟩,
    ⟨9,11,true,(404857/500000)⟩,
    ⟨10,12,true,(464667/1000000)⟩,
    ⟨10,13,true,(170467/250000)⟩]

def state11 : Box := [((66171/500000),(206369/500000)),
    ((21437/200000),(308597/1000000)),
    ((314233/500000),(100763/125000)),
    ((461011/1000000),(665001/1000000)),
    ((21437/200000),(422387/1000000)),
    ((2671/4000),(1)),
    ((13797/31250),(592583/1000000)),
    ((149511/1000000),(268611/1000000)),
    ((434921/500000),(1)),
    ((24727/125000),(431249/1000000)),
    ((31241/50000),(470011/500000)),
    ((404857/500000),(1)),
    ((464667/1000000),(806703/1000000)),
    ((170467/250000),(444177/500000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨11,10,false,(913197/1000000)⟩,
    ⟨12,12,false,(791887/1000000)⟩,
    ⟨13,5,false,(243569/250000)⟩,
    ⟨14,13,false,(442309/500000)⟩,
    ⟨15,5,true,(336187/500000)⟩,
    ⟨16,2,false,(100117/125000)⟩,
    ⟨16,9,false,(12959/31250)⟩,
    ⟨17,0,false,(386183/1000000)⟩]

def state12 : Box := [((66171/500000),(386183/1000000)),
    ((21437/200000),(308597/1000000)),
    ((314233/500000),(100117/125000)),
    ((461011/1000000),(665001/1000000)),
    ((21437/200000),(422387/1000000)),
    ((336187/500000),(243569/250000)),
    ((13797/31250),(592583/1000000)),
    ((149511/1000000),(268611/1000000)),
    ((434921/500000),(1)),
    ((24727/125000),(12959/31250)),
    ((31241/50000),(913197/1000000)),
    ((404857/500000),(1)),
    ((464667/1000000),(791887/1000000)),
    ((170467/250000),(442309/500000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨17,7,true,(152617/1000000)⟩,
    ⟨0,0,true,(134053/1000000)⟩,
    ⟨1,1,true,(27671/250000)⟩,
    ⟨3,9,true,(43127/200000)⟩,
    ⟨4,4,true,(27671/250000)⟩,
    ⟨6,1,false,(289727/1000000)⟩,
    ⟨6,3,true,(59329/125000)⟩,
    ⟨6,6,true,(45463/100000)⟩]

def state13 : Box := [((134053/1000000),(386183/1000000)),
    ((27671/250000),(289727/1000000)),
    ((314233/500000),(100117/125000)),
    ((59329/125000),(665001/1000000)),
    ((27671/250000),(422387/1000000)),
    ((336187/500000),(243569/250000)),
    ((45463/100000),(592583/1000000)),
    ((152617/1000000),(268611/1000000)),
    ((434921/500000),(1)),
    ((43127/200000),(12959/31250)),
    ((31241/50000),(913197/1000000)),
    ((404857/500000),(1)),
    ((464667/1000000),(791887/1000000)),
    ((170467/250000),(442309/500000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨6,7,false,(127887/500000)⟩,
    ⟨7,2,false,(396521/500000)⟩,
    ⟨7,8,true,(88879/100000)⟩,
    ⟨8,2,true,(652259/1000000)⟩,
    ⟨8,6,false,(7167/12500)⟩,
    ⟨9,3,false,(652343/1000000)⟩,
    ⟨9,4,false,(382141/1000000)⟩,
    ⟨9,10,true,(32087/50000)⟩]

def state14 : Box := [((134053/1000000),(386183/1000000)),
    ((27671/250000),(289727/1000000)),
    ((652259/1000000),(396521/500000)),
    ((59329/125000),(652343/1000000)),
    ((27671/250000),(382141/1000000)),
    ((336187/500000),(243569/250000)),
    ((45463/100000),(7167/12500)),
    ((152617/1000000),(127887/500000)),
    ((88879/100000),(1)),
    ((43127/200000),(12959/31250)),
    ((32087/50000),(913197/1000000)),
    ((404857/500000),(1)),
    ((464667/1000000),(791887/1000000)),
    ((170467/250000),(442309/500000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨9,11,true,(167927/200000)⟩,
    ⟨10,12,true,(96603/200000)⟩,
    ⟨10,13,true,(14043/20000)⟩,
    ⟨11,10,false,(109447/125000)⟩,
    ⟨12,12,false,(384549/500000)⟩,
    ⟨13,5,false,(935721/1000000)⟩,
    ⟨14,13,false,(175683/200000)⟩,
    ⟨15,5,true,(683449/1000000)⟩]

def state15 : Box := [((134053/1000000),(386183/1000000)),
    ((27671/250000),(289727/1000000)),
    ((652259/1000000),(396521/500000)),
    ((59329/125000),(652343/1000000)),
    ((27671/250000),(382141/1000000)),
    ((683449/1000000),(935721/1000000)),
    ((45463/100000),(7167/12500)),
    ((152617/1000000),(127887/500000)),
    ((88879/100000),(1)),
    ((43127/200000),(12959/31250)),
    ((32087/50000),(109447/125000)),
    ((167927/200000),(1)),
    ((96603/200000),(384549/500000)),
    ((14043/20000),(175683/200000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨16,2,false,(196761/250000)⟩,
    ⟨16,3,true,(19323/40000)⟩,
    ⟨16,9,false,(384903/1000000)⟩,
    ⟨17,0,false,(344349/1000000)⟩,
    ⟨17,7,true,(157681/1000000)⟩]

def state16 : Box := [((134053/1000000),(344349/1000000)),
    ((27671/250000),(289727/1000000)),
    ((652259/1000000),(196761/250000)),
    ((19323/40000),(652343/1000000)),
    ((27671/250000),(382141/1000000)),
    ((683449/1000000),(935721/1000000)),
    ((45463/100000),(7167/12500)),
    ((157681/1000000),(127887/500000)),
    ((88879/100000),(1)),
    ((43127/200000),(384903/1000000)),
    ((32087/50000),(109447/125000)),
    ((167927/200000),(1)),
    ((96603/200000),(384549/500000)),
    ((14043/20000),(175683/200000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def final : Box := state16

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context41.given) : Box.Holds initial phys := by
  have hs := Context41.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context33.given := by
    have hc : Context33.given.all (Context41.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage95Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context41.given) : Box.Holds final phys := by
  have hs := Context41.facts_hold S ht hgiven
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
  exact h17

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage114Coordinates
