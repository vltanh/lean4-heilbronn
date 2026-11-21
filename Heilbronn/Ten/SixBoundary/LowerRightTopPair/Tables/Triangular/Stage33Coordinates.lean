module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context11
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage32Coordinates

/-! The coordinate refinements of stage 33 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Coordinates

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

def initial : Box := [((3197/25000),(79089/125000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((49909/250000),(508659/1000000)),
    ((278479/1000000),(129813/200000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage32Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor8.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor16 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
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
    factor16]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨5,6,true,(10399/31250)⟩,
    ⟨5,7,false,(646399/1000000)⟩,
    ⟨8,2,true,(590097/1000000)⟩,
    ⟨8,7,false,(489411/1000000)⟩,
    ⟨15,9,false,(28801/62500)⟩,
    ⟨16,0,false,(628823/1000000)⟩,
    ⟨2,0,false,(386441/1000000)⟩,
    ⟨2,7,true,(316891/1000000)⟩]

def state0 : Box := [((3197/25000),(386441/1000000)),
    ((26659/250000),(349/1000)),
    ((590097/1000000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((10399/31250),(508659/1000000)),
    ((316891/1000000),(489411/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(28801/62500)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨5,1,false,(8431/25000)⟩,
    ⟨5,6,true,(351131/1000000)⟩,
    ⟨7,8,true,(801553/1000000)⟩,
    ⟨8,2,true,(650161/1000000)⟩,
    ⟨8,5,true,(148007/200000)⟩,
    ⟨8,6,false,(119157/250000)⟩,
    ⟨8,7,false,(467389/1000000)⟩,
    ⟨15,9,false,(210931/500000)⟩]

def state1 : Box := [((3197/25000),(386441/1000000)),
    ((26659/250000),(8431/25000)),
    ((650161/1000000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((148007/200000),(1)),
    ((351131/1000000),(119157/250000)),
    ((316891/1000000),(467389/1000000)),
    ((801553/1000000),(1)),
    ((3197/25000),(210931/500000)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨2,0,false,(175827/500000)⟩,
    ⟨2,7,true,(322189/1000000)⟩,
    ⟨5,1,false,(288049/1000000)⟩,
    ⟨5,6,true,(5526/15625)⟩,
    ⟨5,10,false,(193271/200000)⟩,
    ⟨7,8,true,(53153/62500)⟩,
    ⟨8,2,true,(32949/50000)⟩,
    ⟨8,5,true,(376569/500000)⟩]

def state2 : Box := [((3197/25000),(175827/500000)),
    ((26659/250000),(288049/1000000)),
    ((32949/50000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((376569/500000),(1)),
    ((5526/15625),(119157/250000)),
    ((322189/1000000),(467389/1000000)),
    ((53153/62500),(1)),
    ((3197/25000),(210931/500000)),
    ((116941/200000),(193271/200000)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨8,6,false,(47221/100000)⟩,
    ⟨8,7,false,(14511/31250)⟩,
    ⟨9,3,false,(168869/250000)⟩,
    ⟨9,4,false,(244143/500000)⟩,
    ⟨9,11,true,(187671/250000)⟩,
    ⟨11,12,false,(828641/1000000)⟩,
    ⟨12,13,false,(445913/500000)⟩,
    ⟨15,2,false,(830167/1000000)⟩]

def state3 : Box := [((3197/25000),(175827/500000)),
    ((26659/250000),(288049/1000000)),
    ((32949/50000),(830167/1000000)),
    ((416403/1000000),(168869/250000)),
    ((26659/250000),(244143/500000)),
    ((376569/500000),(1)),
    ((5526/15625),(47221/100000)),
    ((322189/1000000),(14511/31250)),
    ((53153/62500),(1)),
    ((3197/25000),(210931/500000)),
    ((116941/200000),(193271/200000)),
    ((187671/250000),(1)),
    ((425347/1000000),(828641/1000000)),
    ((156151/250000),(445913/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨15,9,false,(80553/200000)⟩,
    ⟨0,0,true,(16067/125000)⟩,
    ⟨1,1,true,(26679/250000)⟩,
    ⟨2,0,false,(346701/1000000)⟩,
    ⟨2,7,true,(20209/62500)⟩,
    ⟨3,4,true,(26679/250000)⟩,
    ⟨4,9,true,(2571/20000)⟩,
    ⟨5,1,false,(140507/500000)⟩]

def state4 : Box := [((16067/125000),(346701/1000000)),
    ((26679/250000),(140507/500000)),
    ((32949/50000),(830167/1000000)),
    ((416403/1000000),(168869/250000)),
    ((26679/250000),(244143/500000)),
    ((376569/500000),(1)),
    ((5526/15625),(47221/100000)),
    ((20209/62500),(14511/31250)),
    ((53153/62500),(1)),
    ((2571/20000),(80553/200000)),
    ((116941/200000),(193271/200000)),
    ((187671/250000),(1)),
    ((425347/1000000),(828641/1000000)),
    ((156151/250000),(445913/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨5,6,true,(35427/100000)⟩,
    ⟨5,10,false,(474727/500000)⟩,
    ⟨6,12,false,(413589/500000)⟩,
    ⟨7,2,false,(829959/1000000)⟩,
    ⟨7,8,true,(21539/25000)⟩,
    ⟨8,2,true,(661/1000)⟩,
    ⟨8,5,true,(37983/50000)⟩,
    ⟨8,6,false,(468597/1000000)⟩]

def state5 : Box := [((16067/125000),(346701/1000000)),
    ((26679/250000),(140507/500000)),
    ((661/1000),(829959/1000000)),
    ((416403/1000000),(168869/250000)),
    ((26679/250000),(244143/500000)),
    ((37983/50000),(1)),
    ((35427/100000),(468597/1000000)),
    ((20209/62500),(14511/31250)),
    ((21539/25000),(1)),
    ((2571/20000),(80553/200000)),
    ((116941/200000),(474727/500000)),
    ((187671/250000),(1)),
    ((425347/1000000),(413589/500000)),
    ((156151/250000),(445913/500000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨8,7,false,(230547/500000)⟩,
    ⟨9,3,false,(668937/1000000)⟩,
    ⟨9,4,false,(94277/200000)⟩,
    ⟨9,10,true,(116957/200000)⟩,
    ⟨9,11,true,(190439/250000)⟩,
    ⟨10,12,true,(431649/1000000)⟩,
    ⟨10,13,true,(31671/50000)⟩,
    ⟨11,12,false,(102731/125000)⟩]

def state6 : Box := [((16067/125000),(346701/1000000)),
    ((26679/250000),(140507/500000)),
    ((661/1000),(829959/1000000)),
    ((416403/1000000),(668937/1000000)),
    ((26679/250000),(94277/200000)),
    ((37983/50000),(1)),
    ((35427/100000),(468597/1000000)),
    ((20209/62500),(230547/500000)),
    ((21539/25000),(1)),
    ((2571/20000),(80553/200000)),
    ((116957/200000),(474727/500000)),
    ((190439/250000),(1)),
    ((431649/1000000),(102731/125000)),
    ((31671/50000),(445913/500000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨12,13,false,(444823/500000)⟩,
    ⟨14,3,true,(10411/25000)⟩,
    ⟨15,2,false,(413951/500000)⟩,
    ⟨15,9,false,(394601/1000000)⟩,
    ⟨0,0,true,(64477/500000)⟩,
    ⟨1,1,true,(6673/62500)⟩,
    ⟨2,0,false,(34157/100000)⟩,
    ⟨2,7,true,(323801/1000000)⟩]

def state7 : Box := [((64477/500000),(34157/100000)),
    ((6673/62500),(140507/500000)),
    ((661/1000),(413951/500000)),
    ((10411/25000),(668937/1000000)),
    ((26679/250000),(94277/200000)),
    ((37983/50000),(1)),
    ((35427/100000),(468597/1000000)),
    ((323801/1000000),(230547/500000)),
    ((21539/25000),(1)),
    ((2571/20000),(394601/1000000)),
    ((116957/200000),(474727/500000)),
    ((190439/250000),(1)),
    ((431649/1000000),(102731/125000)),
    ((31671/50000),(444823/500000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨3,4,true,(6673/62500)⟩,
    ⟨4,9,true,(128963/1000000)⟩,
    ⟨5,1,false,(275427/1000000)⟩,
    ⟨5,6,true,(7091/20000)⟩,
    ⟨5,10,false,(468499/500000)⟩,
    ⟨6,12,false,(813683/1000000)⟩,
    ⟨7,2,false,(82777/100000)⟩,
    ⟨7,8,true,(865381/1000000)⟩]

def state8 : Box := [((64477/500000),(34157/100000)),
    ((6673/62500),(275427/1000000)),
    ((661/1000),(82777/100000)),
    ((10411/25000),(668937/1000000)),
    ((6673/62500),(94277/200000)),
    ((37983/50000),(1)),
    ((7091/20000),(468597/1000000)),
    ((323801/1000000),(230547/500000)),
    ((865381/1000000),(1)),
    ((128963/1000000),(394601/1000000)),
    ((116957/200000),(468499/500000)),
    ((190439/250000),(1)),
    ((431649/1000000),(813683/1000000)),
    ((31671/50000),(444823/500000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨8,2,true,(661861/1000000)⟩,
    ⟨8,5,true,(762927/1000000)⟩,
    ⟨8,6,false,(233369/500000)⟩,
    ⟨8,7,false,(459331/1000000)⟩,
    ⟨9,3,false,(663949/1000000)⟩,
    ⟨9,4,false,(458899/1000000)⟩,
    ⟨9,10,true,(584867/1000000)⟩,
    ⟨9,11,true,(192487/250000)⟩]

def state9 : Box := [((64477/500000),(34157/100000)),
    ((6673/62500),(275427/1000000)),
    ((661861/1000000),(82777/100000)),
    ((10411/25000),(663949/1000000)),
    ((6673/62500),(458899/1000000)),
    ((762927/1000000),(1)),
    ((7091/20000),(233369/500000)),
    ((323801/1000000),(459331/1000000)),
    ((865381/1000000),(1)),
    ((128963/1000000),(394601/1000000)),
    ((584867/1000000),(468499/500000)),
    ((192487/250000),(1)),
    ((431649/1000000),(813683/1000000)),
    ((31671/50000),(444823/500000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨10,12,true,(435049/1000000)⟩,
    ⟨10,13,true,(642279/1000000)⟩,
    ⟨12,13,false,(887983/1000000)⟩,
    ⟨14,3,true,(83293/200000)⟩,
    ⟨15,2,false,(206541/250000)⟩,
    ⟨15,9,false,(77783/200000)⟩,
    ⟨0,0,true,(5171/40000)⟩,
    ⟨1,1,true,(106807/1000000)⟩]

def state10 : Box := [((5171/40000),(34157/100000)),
    ((106807/1000000),(275427/1000000)),
    ((661861/1000000),(206541/250000)),
    ((83293/200000),(663949/1000000)),
    ((6673/62500),(458899/1000000)),
    ((762927/1000000),(1)),
    ((7091/20000),(233369/500000)),
    ((323801/1000000),(459331/1000000)),
    ((865381/1000000),(1)),
    ((128963/1000000),(77783/200000)),
    ((584867/1000000),(468499/500000)),
    ((192487/250000),(1)),
    ((435049/1000000),(813683/1000000)),
    ((642279/1000000),(887983/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨2,0,false,(338793/1000000)⟩,
    ⟨2,7,true,(162049/500000)⟩,
    ⟨3,4,true,(106807/1000000)⟩,
    ⟨4,9,true,(64641/500000)⟩,
    ⟨5,1,false,(272501/1000000)⟩,
    ⟨5,6,true,(70949/200000)⟩,
    ⟨5,10,false,(930419/1000000)⟩,
    ⟨6,12,false,(403009/500000)⟩]

def state11 : Box := [((5171/40000),(338793/1000000)),
    ((106807/1000000),(272501/1000000)),
    ((661861/1000000),(206541/250000)),
    ((83293/200000),(663949/1000000)),
    ((106807/1000000),(458899/1000000)),
    ((762927/1000000),(1)),
    ((70949/200000),(233369/500000)),
    ((162049/500000),(459331/1000000)),
    ((865381/1000000),(1)),
    ((64641/500000),(77783/200000)),
    ((584867/1000000),(930419/1000000)),
    ((192487/250000),(1)),
    ((435049/1000000),(403009/500000)),
    ((642279/1000000),(887983/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨7,2,false,(41303/50000)⟩,
    ⟨7,8,true,(867773/1000000)⟩,
    ⟨8,2,true,(16561/25000)⟩,
    ⟨8,5,true,(765357/1000000)⟩,
    ⟨8,6,false,(58167/125000)⟩,
    ⟨8,7,false,(57247/125000)⟩,
    ⟨9,3,false,(661249/1000000)⟩,
    ⟨9,4,false,(452299/1000000)⟩]

def state12 : Box := [((5171/40000),(338793/1000000)),
    ((106807/1000000),(272501/1000000)),
    ((16561/25000),(41303/50000)),
    ((83293/200000),(661249/1000000)),
    ((106807/1000000),(452299/1000000)),
    ((765357/1000000),(1)),
    ((70949/200000),(58167/125000)),
    ((162049/500000),(57247/125000)),
    ((867773/1000000),(1)),
    ((64641/500000),(77783/200000)),
    ((584867/1000000),(930419/1000000)),
    ((192487/250000),(1)),
    ((435049/1000000),(403009/500000)),
    ((642279/1000000),(887983/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨9,10,true,(584927/1000000)⟩,
    ⟨9,11,true,(154857/200000)⟩,
    ⟨10,12,true,(10941/25000)⟩,
    ⟨10,13,true,(161829/250000)⟩,
    ⟨12,13,false,(887083/1000000)⟩,
    ⟨13,10,true,(293111/500000)⟩,
    ⟨14,3,true,(416483/1000000)⟩,
    ⟨15,2,false,(412589/500000)⟩]

def state13 : Box := [((5171/40000),(338793/1000000)),
    ((106807/1000000),(272501/1000000)),
    ((16561/25000),(412589/500000)),
    ((416483/1000000),(661249/1000000)),
    ((106807/1000000),(452299/1000000)),
    ((765357/1000000),(1)),
    ((70949/200000),(58167/125000)),
    ((162049/500000),(57247/125000)),
    ((867773/1000000),(1)),
    ((64641/500000),(77783/200000)),
    ((293111/500000),(930419/1000000)),
    ((154857/200000),(1)),
    ((10941/25000),(403009/500000)),
    ((161829/250000),(887083/1000000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨15,9,false,(385743/1000000)⟩]

def state14 : Box := [((5171/40000),(338793/1000000)),
    ((106807/1000000),(272501/1000000)),
    ((16561/25000),(412589/500000)),
    ((416483/1000000),(661249/1000000)),
    ((106807/1000000),(452299/1000000)),
    ((765357/1000000),(1)),
    ((70949/200000),(58167/125000)),
    ((162049/500000),(57247/125000)),
    ((867773/1000000),(1)),
    ((64641/500000),(385743/1000000)),
    ((293111/500000),(930419/1000000)),
    ((154857/200000),(1)),
    ((10941/25000),(403009/500000)),
    ((161829/250000),(887083/1000000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def final : Box := state14

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context11.given) : Box.Holds initial phys := by
  have hs := Context11.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context10.given := by
    have hc : Context10.given.all (Context11.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage32Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context11.given) : Box.Holds final phys := by
  have hs := Context11.facts_hold S ht hgiven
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
  exact h15

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Coordinates
