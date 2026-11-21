module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context20
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage60Coordinates

/-! The coordinate refinements of stage 61 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage61Coordinates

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

def initial : Box := [((3197/25000),(640649/1000000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((120273/1000000),(496431/1000000)),
    ((293143/1000000),(744239/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage60Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-13857/20000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor8.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor12.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor13.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor15 : Polynomial := [((1),[4]),
    ((-1),[1])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hbf]

def factor16 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor18 : Polynomial := [((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.1]

def factor19 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor20 : Polynomial := [((1),[2,5,6]),
    ((-1),[1,5,6]),
    ((-93/1000),[2]),
    ((-93/1000),[1])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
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
    factor17,
    factor18,
    factor19,
    factor20]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context20.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor18_nonneg S ht hbox hs,
    factor19_nonneg S ht hbox hs,
    factor20_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨4,0,false,(4013/15625)⟩,
    ⟨4,4,false,(149187/500000)⟩,
    ⟨4,10,true,(867907/1000000)⟩,
    ⟨11,8,false,(234749/250000)⟩,
    ⟨13,5,false,(491411/500000)⟩,
    ⟨15,1,false,(149187/500000)⟩,
    ⟨16,2,true,(551477/1000000)⟩,
    ⟨18,2,false,(803763/1000000)⟩]

def state0 : Box := [((3197/25000),(4013/15625)),
    ((26659/250000),(149187/500000)),
    ((551477/1000000),(803763/1000000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(149187/500000)),
    ((324991/500000),(491411/500000)),
    ((120273/1000000),(496431/1000000)),
    ((293143/1000000),(744239/1000000)),
    ((762403/1000000),(234749/250000)),
    ((3197/25000),(3029/6250)),
    ((867907/1000000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨19,9,false,(480351/1000000)⟩,
    ⟨20,6,true,(61787/500000)⟩,
    ⟨0,0,true,(33351/250000)⟩,
    ⟨1,1,true,(54743/500000)⟩,
    ⟨2,4,true,(54743/500000)⟩,
    ⟨3,6,true,(127497/1000000)⟩,
    ⟨4,0,false,(127661/500000)⟩,
    ⟨4,4,false,(291863/1000000)⟩]

def state1 : Box := [((33351/250000),(127661/500000)),
    ((54743/500000),(149187/500000)),
    ((551477/1000000),(803763/1000000)),
    ((416403/1000000),(343849/500000)),
    ((54743/500000),(291863/1000000)),
    ((324991/500000),(491411/500000)),
    ((127497/1000000),(496431/1000000)),
    ((293143/1000000),(744239/1000000)),
    ((762403/1000000),(234749/250000)),
    ((3197/25000),(480351/1000000)),
    ((867907/1000000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨4,10,true,(437359/500000)⟩,
    ⟨5,7,true,(302303/1000000)⟩,
    ⟨6,9,true,(2093/15625)⟩,
    ⟨7,2,false,(756293/1000000)⟩,
    ⟨7,8,true,(30963/40000)⟩,
    ⟨7,9,false,(386817/1000000)⟩,
    ⟨8,6,false,(214521/500000)⟩,
    ⟨8,7,false,(694169/1000000)⟩]

def state2 : Box := [((33351/250000),(127661/500000)),
    ((54743/500000),(149187/500000)),
    ((551477/1000000),(756293/1000000)),
    ((416403/1000000),(343849/500000)),
    ((54743/500000),(291863/1000000)),
    ((324991/500000),(491411/500000)),
    ((127497/1000000),(214521/500000)),
    ((302303/1000000),(694169/1000000)),
    ((30963/40000),(234749/250000)),
    ((2093/15625),(386817/1000000)),
    ((437359/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨9,3,false,(343349/500000)⟩,
    ⟨9,11,true,(145941/200000)⟩,
    ⟨10,12,true,(427689/1000000)⟩,
    ⟨10,13,true,(62527/100000)⟩,
    ⟨11,8,false,(28881/31250)⟩,
    ⟨13,5,false,(490037/500000)⟩,
    ⟨14,13,false,(447783/500000)⟩,
    ⟨15,1,false,(291863/1000000)⟩]

def state3 : Box := [((33351/250000),(127661/500000)),
    ((54743/500000),(291863/1000000)),
    ((551477/1000000),(756293/1000000)),
    ((416403/1000000),(343349/500000)),
    ((54743/500000),(291863/1000000)),
    ((324991/500000),(490037/500000)),
    ((127497/1000000),(214521/500000)),
    ((302303/1000000),(694169/1000000)),
    ((30963/40000),(28881/31250)),
    ((2093/15625),(386817/1000000)),
    ((437359/500000),(1)),
    ((145941/200000),(1)),
    ((427689/1000000),(210161/250000)),
    ((62527/100000),(447783/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨16,2,true,(553023/1000000)⟩,
    ⟨16,5,true,(358329/500000)⟩,
    ⟨17,3,true,(52217/125000)⟩,
    ⟨0,0,true,(143783/1000000)⟩,
    ⟨1,1,true,(22241/200000)⟩,
    ⟨2,4,true,(22241/200000)⟩,
    ⟨3,6,true,(25841/200000)⟩,
    ⟨4,0,false,(254281/1000000)⟩]

def state4 : Box := [((143783/1000000),(254281/1000000)),
    ((22241/200000),(291863/1000000)),
    ((553023/1000000),(756293/1000000)),
    ((52217/125000),(343349/500000)),
    ((22241/200000),(291863/1000000)),
    ((358329/500000),(490037/500000)),
    ((25841/200000),(214521/500000)),
    ((302303/1000000),(694169/1000000)),
    ((30963/40000),(28881/31250)),
    ((2093/15625),(386817/1000000)),
    ((437359/500000),(1)),
    ((145941/200000),(1)),
    ((427689/1000000),(210161/250000)),
    ((62527/100000),(447783/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨4,4,false,(278821/1000000)⟩,
    ⟨4,10,true,(442649/500000)⟩,
    ⟨5,7,true,(312487/1000000)⟩,
    ⟨6,9,true,(72083/500000)⟩,
    ⟨7,2,false,(73263/100000)⟩,
    ⟨7,3,true,(42417/100000)⟩,
    ⟨7,8,true,(195573/250000)⟩,
    ⟨7,9,false,(362169/1000000)⟩]

def state5 : Box := [((143783/1000000),(254281/1000000)),
    ((22241/200000),(291863/1000000)),
    ((553023/1000000),(73263/100000)),
    ((42417/100000),(343349/500000)),
    ((22241/200000),(278821/1000000)),
    ((358329/500000),(490037/500000)),
    ((25841/200000),(214521/500000)),
    ((312487/1000000),(694169/1000000)),
    ((195573/250000),(28881/31250)),
    ((72083/500000),(362169/1000000)),
    ((442649/500000),(1)),
    ((145941/200000),(1)),
    ((427689/1000000),(210161/250000)),
    ((62527/100000),(447783/500000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨8,6,false,(101037/250000)⟩,
    ⟨8,7,false,(680291/1000000)⟩,
    ⟨9,3,false,(171523/250000)⟩,
    ⟨9,11,true,(369039/500000)⟩,
    ⟨10,12,true,(86781/200000)⟩,
    ⟨10,13,true,(632049/1000000)⟩,
    ⟨11,8,false,(180351/200000)⟩,
    ⟨12,12,false,(419247/500000)⟩]

def state6 : Box := [((143783/1000000),(254281/1000000)),
    ((22241/200000),(291863/1000000)),
    ((553023/1000000),(73263/100000)),
    ((42417/100000),(171523/250000)),
    ((22241/200000),(278821/1000000)),
    ((358329/500000),(490037/500000)),
    ((25841/200000),(101037/250000)),
    ((312487/1000000),(680291/1000000)),
    ((195573/250000),(180351/200000)),
    ((72083/500000),(362169/1000000)),
    ((442649/500000),(1)),
    ((369039/500000),(1)),
    ((86781/200000),(419247/500000)),
    ((632049/1000000),(447783/500000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨13,5,false,(972309/1000000)⟩,
    ⟨14,13,false,(223841/250000)⟩,
    ⟨15,1,false,(278821/1000000)⟩,
    ⟨16,2,true,(1742/3125)⟩,
    ⟨16,5,true,(147961/200000)⟩,
    ⟨20,6,true,(129881/1000000)⟩,
    ⟨0,0,true,(18707/125000)⟩,
    ⟨1,1,true,(14131/125000)⟩]

def state7 : Box := [((18707/125000),(254281/1000000)),
    ((14131/125000),(278821/1000000)),
    ((1742/3125),(73263/100000)),
    ((42417/100000),(171523/250000)),
    ((22241/200000),(278821/1000000)),
    ((147961/200000),(972309/1000000)),
    ((129881/1000000),(101037/250000)),
    ((312487/1000000),(680291/1000000)),
    ((195573/250000),(180351/200000)),
    ((72083/500000),(362169/1000000)),
    ((442649/500000),(1)),
    ((369039/500000),(1)),
    ((86781/200000),(419247/500000)),
    ((632049/1000000),(223841/250000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨2,4,true,(14131/125000)⟩,
    ⟨3,6,true,(65507/500000)⟩,
    ⟨4,0,false,(126113/500000)⟩,
    ⟨4,4,false,(53531/200000)⟩,
    ⟨4,10,true,(446507/500000)⟩,
    ⟨5,7,true,(319747/1000000)⟩,
    ⟨6,9,true,(150101/1000000)⟩,
    ⟨7,2,false,(175183/250000)⟩]

def state8 : Box := [((18707/125000),(126113/500000)),
    ((14131/125000),(278821/1000000)),
    ((1742/3125),(175183/250000)),
    ((42417/100000),(171523/250000)),
    ((14131/125000),(53531/200000)),
    ((147961/200000),(972309/1000000)),
    ((65507/500000),(101037/250000)),
    ((319747/1000000),(680291/1000000)),
    ((195573/250000),(180351/200000)),
    ((150101/1000000),(362169/1000000)),
    ((446507/500000),(1)),
    ((369039/500000),(1)),
    ((86781/200000),(419247/500000)),
    ((632049/1000000),(223841/250000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨7,3,true,(463031/1000000)⟩,
    ⟨7,8,true,(197453/250000)⟩,
    ⟨7,9,false,(80911/250000)⟩,
    ⟨8,6,false,(187323/500000)⟩,
    ⟨8,7,false,(657801/1000000)⟩,
    ⟨9,3,false,(2142/3125)⟩,
    ⟨9,11,true,(777591/1000000)⟩,
    ⟨10,12,true,(459077/1000000)⟩]

def state9 : Box := [((18707/125000),(126113/500000)),
    ((14131/125000),(278821/1000000)),
    ((1742/3125),(175183/250000)),
    ((463031/1000000),(2142/3125)),
    ((14131/125000),(53531/200000)),
    ((147961/200000),(972309/1000000)),
    ((65507/500000),(187323/500000)),
    ((319747/1000000),(657801/1000000)),
    ((197453/250000),(180351/200000)),
    ((150101/1000000),(80911/250000)),
    ((446507/500000),(1)),
    ((777591/1000000),(1)),
    ((459077/1000000),(419247/500000)),
    ((632049/1000000),(223841/250000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨10,13,true,(665661/1000000)⟩,
    ⟨11,8,false,(444577/500000)⟩,
    ⟨12,12,false,(413403/500000)⟩,
    ⟨13,5,false,(119287/125000)⟩,
    ⟨14,13,false,(895147/1000000)⟩,
    ⟨15,1,false,(53531/200000)⟩,
    ⟨16,2,true,(283981/500000)⟩,
    ⟨16,5,true,(386741/500000)⟩]

def state10 : Box := [((18707/125000),(126113/500000)),
    ((14131/125000),(53531/200000)),
    ((283981/500000),(175183/250000)),
    ((463031/1000000),(2142/3125)),
    ((14131/125000),(53531/200000)),
    ((386741/500000),(119287/125000)),
    ((65507/500000),(187323/500000)),
    ((319747/1000000),(657801/1000000)),
    ((197453/250000),(444577/500000)),
    ((150101/1000000),(80911/250000)),
    ((446507/500000),(1)),
    ((777591/1000000),(1)),
    ((459077/1000000),(413403/500000)),
    ((665661/1000000),(895147/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨20,6,true,(67473/500000)⟩,
    ⟨0,0,true,(19781/125000)⟩,
    ⟨1,1,true,(116827/1000000)⟩,
    ⟨2,4,true,(116827/1000000)⟩,
    ⟨4,0,false,(6123/25000)⟩,
    ⟨4,4,false,(12021/50000)⟩,
    ⟨4,10,true,(909063/1000000)⟩,
    ⟨5,7,true,(13393/40000)⟩]

def state11 : Box := [((19781/125000),(6123/25000)),
    ((116827/1000000),(53531/200000)),
    ((283981/500000),(175183/250000)),
    ((463031/1000000),(2142/3125)),
    ((116827/1000000),(12021/50000)),
    ((386741/500000),(119287/125000)),
    ((67473/500000),(187323/500000)),
    ((13393/40000),(657801/1000000)),
    ((197453/250000),(444577/500000)),
    ((150101/1000000),(80911/250000)),
    ((909063/1000000),(1)),
    ((777591/1000000),(1)),
    ((459077/1000000),(413403/500000)),
    ((665661/1000000),(895147/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨6,9,true,(19909/125000)⟩,
    ⟨7,2,false,(169713/250000)⟩,
    ⟨7,3,true,(62973/125000)⟩,
    ⟨7,8,true,(804031/1000000)⟩,
    ⟨7,9,false,(294321/1000000)⟩,
    ⟨8,6,false,(21451/62500)⟩,
    ⟨8,7,false,(1569/2500)⟩,
    ⟨9,3,false,(342047/500000)⟩]

def state12 : Box := [((19781/125000),(6123/25000)),
    ((116827/1000000),(53531/200000)),
    ((283981/500000),(169713/250000)),
    ((62973/125000),(342047/500000)),
    ((116827/1000000),(12021/50000)),
    ((386741/500000),(119287/125000)),
    ((67473/500000),(21451/62500)),
    ((13393/40000),(1569/2500)),
    ((804031/1000000),(444577/500000)),
    ((19909/125000),(294321/1000000)),
    ((909063/1000000),(1)),
    ((777591/1000000),(1)),
    ((459077/1000000),(413403/500000)),
    ((665661/1000000),(895147/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨9,11,true,(81969/100000)⟩,
    ⟨10,12,true,(30679/62500)⟩,
    ⟨10,13,true,(176599/250000)⟩,
    ⟨11,8,false,(437859/500000)⟩,
    ⟨12,12,false,(406291/500000)⟩,
    ⟨13,5,false,(233659/250000)⟩,
    ⟨14,13,false,(447349/500000)⟩,
    ⟨15,1,false,(12021/50000)⟩]

def state13 : Box := [((19781/125000),(6123/25000)),
    ((116827/1000000),(12021/50000)),
    ((283981/500000),(169713/250000)),
    ((62973/125000),(342047/500000)),
    ((116827/1000000),(12021/50000)),
    ((386741/500000),(233659/250000)),
    ((67473/500000),(21451/62500)),
    ((13393/40000),(1569/2500)),
    ((804031/1000000),(437859/500000)),
    ((19909/125000),(294321/1000000)),
    ((909063/1000000),(1)),
    ((81969/100000),(1)),
    ((30679/62500),(406291/500000)),
    ((176599/250000),(447349/500000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨16,2,true,(579909/1000000)⟩,
    ⟨16,5,true,(199603/250000)⟩,
    ⟨20,6,true,(140871/1000000)⟩,
    ⟨0,0,true,(165473/1000000)⟩,
    ⟨1,1,true,(12091/100000)⟩,
    ⟨2,4,true,(12091/100000)⟩,
    ⟨4,0,false,(14791/62500)⟩,
    ⟨4,4,false,(2707/12500)⟩]

def state14 : Box := [((165473/1000000),(14791/62500)),
    ((12091/100000),(12021/50000)),
    ((579909/1000000),(169713/250000)),
    ((62973/125000),(342047/500000)),
    ((12091/100000),(2707/12500)),
    ((199603/250000),(233659/250000)),
    ((140871/1000000),(21451/62500)),
    ((13393/40000),(1569/2500)),
    ((804031/1000000),(437859/500000)),
    ((19909/125000),(294321/1000000)),
    ((909063/1000000),(1)),
    ((81969/100000),(1)),
    ((30679/62500),(406291/500000)),
    ((176599/250000),(447349/500000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨4,10,true,(115627/125000)⟩,
    ⟨5,7,true,(350633/1000000)⟩,
    ⟨6,9,true,(166683/1000000)⟩,
    ⟨7,2,false,(32797/50000)⟩,
    ⟨7,3,true,(110221/200000)⟩,
    ⟨7,8,true,(204553/250000)⟩,
    ⟨7,9,false,(32541/125000)⟩,
    ⟨8,6,false,(155179/500000)⟩]

def state15 : Box := [((165473/1000000),(14791/62500)),
    ((12091/100000),(12021/50000)),
    ((579909/1000000),(32797/50000)),
    ((110221/200000),(342047/500000)),
    ((12091/100000),(2707/12500)),
    ((199603/250000),(233659/250000)),
    ((140871/1000000),(155179/500000)),
    ((350633/1000000),(1569/2500)),
    ((204553/250000),(437859/500000)),
    ((166683/1000000),(32541/125000)),
    ((115627/125000),(1)),
    ((81969/100000),(1)),
    ((30679/62500),(406291/500000)),
    ((176599/250000),(447349/500000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨8,7,false,(592131/1000000)⟩,
    ⟨9,3,false,(682627/1000000)⟩,
    ⟨9,11,true,(434239/500000)⟩,
    ⟨10,12,true,(267151/500000)⟩,
    ⟨10,13,true,(376299/500000)⟩,
    ⟨11,8,false,(857039/1000000)⟩,
    ⟨11,10,false,(194071/200000)⟩,
    ⟨11,11,true,(904123/1000000)⟩]

def state16 : Box := [((165473/1000000),(14791/62500)),
    ((12091/100000),(12021/50000)),
    ((579909/1000000),(32797/50000)),
    ((110221/200000),(682627/1000000)),
    ((12091/100000),(2707/12500)),
    ((199603/250000),(233659/250000)),
    ((140871/1000000),(155179/500000)),
    ((350633/1000000),(592131/1000000)),
    ((204553/250000),(857039/1000000)),
    ((166683/1000000),(32541/125000)),
    ((115627/125000),(194071/200000)),
    ((904123/1000000),(1)),
    ((267151/500000),(406291/500000)),
    ((376299/500000),(447349/500000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨12,12,false,(779519/1000000)⟩,
    ⟨13,5,false,(90417/100000)⟩,
    ⟨14,13,false,(890517/1000000)⟩,
    ⟨15,1,false,(2707/12500)⟩,
    ⟨16,2,true,(599449/1000000)⟩,
    ⟨16,5,true,(826301/1000000)⟩,
    ⟨20,6,true,(29869/200000)⟩]

def state17 : Box := [((165473/1000000),(14791/62500)),
    ((12091/100000),(2707/12500)),
    ((599449/1000000),(32797/50000)),
    ((110221/200000),(682627/1000000)),
    ((12091/100000),(2707/12500)),
    ((826301/1000000),(90417/100000)),
    ((29869/200000),(155179/500000)),
    ((350633/1000000),(592131/1000000)),
    ((204553/250000),(857039/1000000)),
    ((166683/1000000),(32541/125000)),
    ((115627/125000),(194071/200000)),
    ((904123/1000000),(1)),
    ((267151/500000),(779519/1000000)),
    ((376299/500000),(890517/1000000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def final : Box := state17

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context20.given) : Box.Holds initial phys := by
  have hs := Context20.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context19.given := by
    have hc : Context19.given.all (Context20.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage60Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context20.given) : Box.Holds final phys := by
  have hs := Context20.facts_hold S ht hgiven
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
  exact h18

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage61Coordinates
