module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context31
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage85Coordinates

/-! The coordinate refinements of stage 89 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage89Coordinates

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

def initial : Box := [((3197/25000),(510469/1000000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((49909/250000),(443623/1000000)),
    ((356471/1000000),(129813/200000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((184717/250000),(1)),
    ((498239/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage85Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor1.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-279/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[10,13]),
    ((1),[2,13]),
    ((1),[11,12]),
    ((-1),[2,11]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor12.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor13.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor14.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hbf]

def factor16 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor18 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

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
    factor18]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context31.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨7,10,false,(971867/1000000)⟩,
    ⟨9,10,false,(871237/1000000)⟩,
    ⟨9,12,true,(41101/62500)⟩,
    ⟨10,3,false,(19847/31250)⟩,
    ⟨10,4,false,(24573/62500)⟩,
    ⟨10,11,true,(812821/1000000)⟩,
    ⟨12,12,false,(794707/1000000)⟩,
    ⟨13,5,false,(479703/500000)⟩]

def state0 : Box := [((3197/25000),(510469/1000000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(19847/31250)),
    ((26659/250000),(24573/62500)),
    ((324991/500000),(479703/500000)),
    ((49909/250000),(443623/1000000)),
    ((356471/1000000),(129813/200000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(871237/1000000)),
    ((812821/1000000),(1)),
    ((41101/62500),(794707/1000000)),
    ((156151/250000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨14,13,false,(27449/31250)⟩,
    ⟨16,2,true,(564937/1000000)⟩,
    ⟨18,2,false,(16333/20000)⟩,
    ⟨18,9,false,(210671/500000)⟩,
    ⟨0,0,true,(130983/1000000)⟩,
    ⟨1,1,true,(112261/1000000)⟩,
    ⟨2,4,true,(112261/1000000)⟩,
    ⟨3,0,false,(461913/1000000)⟩]

def state1 : Box := [((130983/1000000),(461913/1000000)),
    ((112261/1000000),(349/1000)),
    ((564937/1000000),(16333/20000)),
    ((416403/1000000),(19847/31250)),
    ((112261/1000000),(24573/62500)),
    ((324991/500000),(479703/500000)),
    ((49909/250000),(443623/1000000)),
    ((356471/1000000),(129813/200000)),
    ((762403/1000000),(1)),
    ((3197/25000),(210671/500000)),
    ((116941/200000),(871237/1000000)),
    ((812821/1000000),(1)),
    ((41101/62500),(794707/1000000)),
    ((156151/250000),(27449/31250))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨3,7,true,(98491/250000)⟩,
    ⟨4,9,true,(132029/1000000)⟩,
    ⟨5,6,true,(205261/1000000)⟩,
    ⟨6,2,false,(815137/1000000)⟩,
    ⟨6,8,true,(801813/1000000)⟩,
    ⟨8,5,true,(679047/1000000)⟩,
    ⟨8,6,false,(9587/25000)⟩,
    ⟨8,7,false,(301863/500000)⟩]

def state2 : Box := [((130983/1000000),(461913/1000000)),
    ((112261/1000000),(349/1000)),
    ((564937/1000000),(815137/1000000)),
    ((416403/1000000),(19847/31250)),
    ((112261/1000000),(24573/62500)),
    ((679047/1000000),(479703/500000)),
    ((205261/1000000),(9587/25000)),
    ((98491/250000),(301863/500000)),
    ((801813/1000000),(1)),
    ((132029/1000000),(210671/500000)),
    ((116941/200000),(871237/1000000)),
    ((812821/1000000),(1)),
    ((41101/62500),(794707/1000000)),
    ((156151/250000),(27449/31250))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨9,10,false,(195977/250000)⟩,
    ⟨9,12,true,(167571/250000)⟩,
    ⟨10,3,false,(146151/250000)⟩,
    ⟨10,4,false,(305839/1000000)⟩,
    ⟨10,10,true,(59033/100000)⟩,
    ⟨10,11,true,(436371/500000)⟩,
    ⟨11,13,true,(328061/500000)⟩,
    ⟨12,12,false,(375941/500000)⟩]

def state3 : Box := [((130983/1000000),(461913/1000000)),
    ((112261/1000000),(349/1000)),
    ((564937/1000000),(815137/1000000)),
    ((416403/1000000),(146151/250000)),
    ((112261/1000000),(305839/1000000)),
    ((679047/1000000),(479703/500000)),
    ((205261/1000000),(9587/25000)),
    ((98491/250000),(301863/500000)),
    ((801813/1000000),(1)),
    ((132029/1000000),(210671/500000)),
    ((59033/100000),(195977/250000)),
    ((436371/500000),(1)),
    ((167571/250000),(375941/500000)),
    ((328061/500000),(27449/31250))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨12,13,false,(876491/1000000)⟩,
    ⟨13,5,false,(5543/6250)⟩,
    ⟨14,13,false,(172307/200000)⟩,
    ⟨15,1,false,(305839/1000000)⟩,
    ⟨16,2,true,(122227/200000)⟩,
    ⟨17,3,true,(209521/500000)⟩,
    ⟨18,2,false,(79451/100000)⟩,
    ⟨18,9,false,(345447/1000000)⟩]

def state4 : Box := [((130983/1000000),(461913/1000000)),
    ((112261/1000000),(305839/1000000)),
    ((122227/200000),(79451/100000)),
    ((209521/500000),(146151/250000)),
    ((112261/1000000),(305839/1000000)),
    ((679047/1000000),(5543/6250)),
    ((205261/1000000),(9587/25000)),
    ((98491/250000),(301863/500000)),
    ((801813/1000000),(1)),
    ((132029/1000000),(345447/1000000)),
    ((59033/100000),(195977/250000)),
    ((436371/500000),(1)),
    ((167571/250000),(375941/500000)),
    ((328061/500000),(172307/200000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨0,0,true,(136313/1000000)⟩,
    ⟨1,1,true,(61953/500000)⟩,
    ⟨2,4,true,(61953/500000)⟩,
    ⟨3,0,false,(17379/50000)⟩,
    ⟨3,6,false,(371263/1000000)⟩,
    ⟨3,7,true,(223889/500000)⟩,
    ⟨4,9,true,(3467/25000)⟩,
    ⟨5,6,true,(108453/500000)⟩]

def state5 : Box := [((136313/1000000),(17379/50000)),
    ((61953/500000),(305839/1000000)),
    ((122227/200000),(79451/100000)),
    ((209521/500000),(146151/250000)),
    ((61953/500000),(305839/1000000)),
    ((679047/1000000),(5543/6250)),
    ((108453/500000),(371263/1000000)),
    ((223889/500000),(301863/500000)),
    ((801813/1000000),(1)),
    ((3467/25000),(345447/1000000)),
    ((59033/100000),(195977/250000)),
    ((436371/500000),(1)),
    ((167571/250000),(375941/500000)),
    ((328061/500000),(172307/200000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨6,2,false,(158289/200000)⟩,
    ⟨6,8,true,(862463/1000000)⟩,
    ⟨8,2,true,(649893/1000000)⟩,
    ⟨8,5,true,(97337/125000)⟩,
    ⟨8,6,false,(28699/100000)⟩,
    ⟨8,7,false,(526313/1000000)⟩,
    ⟨9,10,false,(331797/500000)⟩,
    ⟨9,12,true,(691577/1000000)⟩]

def state6 : Box := [((136313/1000000),(17379/50000)),
    ((61953/500000),(305839/1000000)),
    ((649893/1000000),(158289/200000)),
    ((209521/500000),(146151/250000)),
    ((61953/500000),(305839/1000000)),
    ((97337/125000),(5543/6250)),
    ((108453/500000),(28699/100000)),
    ((223889/500000),(526313/1000000)),
    ((862463/1000000),(1)),
    ((3467/25000),(345447/1000000)),
    ((59033/100000),(331797/500000)),
    ((436371/500000),(1)),
    ((691577/1000000),(375941/500000)),
    ((328061/500000),(172307/200000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨10,3,false,(96607/200000)⟩,
    ⟨10,4,false,(183353/1000000)⟩,
    ⟨10,10,true,(604147/1000000)⟩,
    ⟨10,11,true,(960579/1000000)⟩,
    ⟨11,13,true,(689727/1000000)⟩]

def state7 : Box := [((136313/1000000),(17379/50000)),
    ((61953/500000),(305839/1000000)),
    ((649893/1000000),(158289/200000)),
    ((209521/500000),(96607/200000)),
    ((61953/500000),(183353/1000000)),
    ((97337/125000),(5543/6250)),
    ((108453/500000),(28699/100000)),
    ((223889/500000),(526313/1000000)),
    ((862463/1000000),(1)),
    ((3467/25000),(345447/1000000)),
    ((604147/1000000),(331797/500000)),
    ((960579/1000000),(1)),
    ((691577/1000000),(375941/500000)),
    ((689727/1000000),(172307/200000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def final : Box := state7

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context31.given) : Box.Holds initial phys := by
  have hs := Context31.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context29.given := by
    have hc : Context29.given.all (Context31.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage85Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context31.given) : Box.Holds final phys := by
  have hs := Context31.facts_hold S ht hgiven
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
  exact h8

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context31.given) : False := by
  have hs := Context31.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor12.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor12_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage89Coordinates
