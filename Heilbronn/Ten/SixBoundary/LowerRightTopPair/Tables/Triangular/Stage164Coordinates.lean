module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context60
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage1Coordinates

/-! The coordinate refinements of stage 164 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage164Coordinates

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

def initial : Box := [((3197/25000),(343849/500000)),
    ((26659/250000),(91813/200000)),
    ((13857/20000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((13857/20000),(1)),
    ((26659/250000),(1982/3125)),
    ((3197/25000),(760593/1000000)),
    ((102210441/123460000),(1)),
    ((3197/25000),(21249559/55059709)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false false true false) Stage1Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-279/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[2,7]),
    ((1),[0,2]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor12.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor13.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor15 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor16 : Polynomial := [((1),[4]),
    ((-1),[1])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hbf]

def factor17 : Polynomial := [((1),[2,5]),
    ((-13857/20000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ht' := Bracket.read_sound hs (b := (0,2,6)) (sg := false) (by decide +kernel)
  linarith only [S.ear_cost (Or.inl ht')]

def factor18 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context60.facts) : 0 ≤ factor18.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context60.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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

def cuts0 : List Cut := [⟨0,0,true,(191821/500000)⟩,
    ⟨0,1,false,(214087/500000)⟩,
    ⟨1,1,true,(75443/500000)⟩,
    ⟨3,6,false,(27179/50000)⟩,
    ⟨3,7,false,(122057/250000)⟩,
    ⟨4,4,true,(75443/500000)⟩,
    ⟨5,6,true,(75443/500000)⟩,
    ⟨6,7,true,(68083/500000)⟩]

def state0 : Box := [((191821/500000),(343849/500000)),
    ((75443/500000),(214087/500000)),
    ((13857/20000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((75443/500000),(521931/1000000)),
    ((13857/20000),(1)),
    ((75443/500000),(27179/50000)),
    ((68083/500000),(122057/250000)),
    ((102210441/123460000),(1)),
    ((3197/25000),(21249559/55059709)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,9,true,(68083/500000)⟩,
    ⟨8,2,false,(831379/1000000)⟩,
    ⟨8,3,true,(438949/1000000)⟩,
    ⟨8,8,true,(8889/10000)⟩,
    ⟨8,9,false,(76983/200000)⟩,
    ⟨9,3,false,(671423/1000000)⟩,
    ⟨9,4,false,(1571/3125)⟩,
    ⟨9,10,true,(324083/500000)⟩]

def state1 : Box := [((191821/500000),(343849/500000)),
    ((75443/500000),(214087/500000)),
    ((13857/20000),(831379/1000000)),
    ((438949/1000000),(671423/1000000)),
    ((75443/500000),(1571/3125)),
    ((13857/20000),(1)),
    ((75443/500000),(27179/50000)),
    ((68083/500000),(122057/250000)),
    ((8889/10000),(1)),
    ((68083/500000),(76983/200000)),
    ((324083/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨9,11,true,(383763/500000)⟩,
    ⟨10,12,true,(237097/500000)⟩,
    ⟨10,13,true,(653769/1000000)⟩,
    ⟨11,10,false,(224679/250000)⟩,
    ⟨12,12,false,(39773/50000)⟩,
    ⟨14,13,false,(875641/1000000)⟩,
    ⟨15,0,false,(671423/1000000)⟩,
    ⟨17,5,true,(416687/500000)⟩]

def state2 : Box := [((191821/500000),(671423/1000000)),
    ((75443/500000),(214087/500000)),
    ((13857/20000),(831379/1000000)),
    ((438949/1000000),(671423/1000000)),
    ((75443/500000),(1571/3125)),
    ((416687/500000),(1)),
    ((75443/500000),(27179/50000)),
    ((68083/500000),(122057/250000)),
    ((8889/10000),(1)),
    ((68083/500000),(76983/200000)),
    ((324083/500000),(224679/250000)),
    ((383763/500000),(1)),
    ((237097/500000),(39773/50000)),
    ((653769/1000000),(875641/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨18,2,false,(206563/250000)⟩,
    ⟨18,9,false,(1152/3125)⟩,
    ⟨0,0,true,(413109/1000000)⟩,
    ⟨0,1,false,(410717/1000000)⟩,
    ⟨1,1,true,(79231/500000)⟩,
    ⟨3,6,false,(20807/40000)⟩,
    ⟨3,7,false,(87251/200000)⟩,
    ⟨4,4,true,(79231/500000)⟩]

def state3 : Box := [((413109/1000000),(671423/1000000)),
    ((79231/500000),(410717/1000000)),
    ((13857/20000),(206563/250000)),
    ((438949/1000000),(671423/1000000)),
    ((79231/500000),(1571/3125)),
    ((416687/500000),(1)),
    ((75443/500000),(20807/40000)),
    ((68083/500000),(87251/200000)),
    ((8889/10000),(1)),
    ((68083/500000),(1152/3125)),
    ((324083/500000),(224679/250000)),
    ((383763/500000),(1)),
    ((237097/500000),(39773/50000)),
    ((653769/1000000),(875641/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨5,6,true,(79231/500000)⟩,
    ⟨6,7,true,(27853/200000)⟩,
    ⟨7,9,true,(27853/200000)⟩,
    ⟨8,2,false,(20631/25000)⟩,
    ⟨8,3,true,(6907/15625)⟩,
    ⟨8,8,true,(89507/100000)⟩,
    ⟨9,3,false,(623103/1000000)⟩,
    ⟨9,4,false,(398673/1000000)⟩]

def state4 : Box := [((413109/1000000),(671423/1000000)),
    ((79231/500000),(410717/1000000)),
    ((13857/20000),(20631/25000)),
    ((6907/15625),(623103/1000000)),
    ((79231/500000),(398673/1000000)),
    ((416687/500000),(1)),
    ((79231/500000),(20807/40000)),
    ((27853/200000),(87251/200000)),
    ((89507/100000),(1)),
    ((27853/200000),(1152/3125)),
    ((324083/500000),(224679/250000)),
    ((383763/500000),(1)),
    ((237097/500000),(39773/50000)),
    ((653769/1000000),(875641/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨9,10,true,(131701/200000)⟩,
    ⟨9,11,true,(26273/31250)⟩,
    ⟨10,12,true,(512709/1000000)⟩,
    ⟨10,13,true,(172043/250000)⟩,
    ⟨11,10,false,(35581/40000)⟩,
    ⟨12,12,false,(784587/1000000)⟩,
    ⟨13,5,false,(939889/1000000)⟩,
    ⟨14,13,false,(218197/250000)⟩]

def state5 : Box := [((413109/1000000),(671423/1000000)),
    ((79231/500000),(410717/1000000)),
    ((13857/20000),(20631/25000)),
    ((6907/15625),(623103/1000000)),
    ((79231/500000),(398673/1000000)),
    ((416687/500000),(939889/1000000)),
    ((79231/500000),(20807/40000)),
    ((27853/200000),(87251/200000)),
    ((89507/100000),(1)),
    ((27853/200000),(1152/3125)),
    ((131701/200000),(35581/40000)),
    ((26273/31250),(1)),
    ((512709/1000000),(784587/1000000)),
    ((172043/250000),(218197/250000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨15,0,false,(623103/1000000)⟩,
    ⟨16,1,false,(398673/1000000)⟩,
    ⟨17,2,true,(737161/1000000)⟩,
    ⟨17,5,true,(839573/1000000)⟩,
    ⟨18,2,false,(807787/1000000)⟩,
    ⟨18,3,true,(493093/1000000)⟩,
    ⟨18,9,false,(10771/40000)⟩,
    ⟨0,0,true,(107419/250000)⟩]

def state6 : Box := [((107419/250000),(623103/1000000)),
    ((79231/500000),(398673/1000000)),
    ((737161/1000000),(807787/1000000)),
    ((493093/1000000),(623103/1000000)),
    ((79231/500000),(398673/1000000)),
    ((839573/1000000),(939889/1000000)),
    ((79231/500000),(20807/40000)),
    ((27853/200000),(87251/200000)),
    ((89507/100000),(1)),
    ((27853/200000),(10771/40000)),
    ((131701/200000),(35581/40000)),
    ((26273/31250),(1)),
    ((512709/1000000),(784587/1000000)),
    ((172043/250000),(218197/250000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨0,1,false,(90007/250000)⟩,
    ⟨1,1,true,(45569/250000)⟩,
    ⟨2,6,true,(203911/1000000)⟩,
    ⟨3,6,false,(59749/125000)⟩,
    ⟨3,7,false,(350683/1000000)⟩,
    ⟨4,4,true,(45569/250000)⟩,
    ⟨6,7,true,(74339/500000)⟩,
    ⟨7,9,true,(74339/500000)⟩]

def state7 : Box := [((107419/250000),(623103/1000000)),
    ((45569/250000),(90007/250000)),
    ((737161/1000000),(807787/1000000)),
    ((493093/1000000),(623103/1000000)),
    ((45569/250000),(398673/1000000)),
    ((839573/1000000),(939889/1000000)),
    ((203911/1000000),(59749/125000)),
    ((74339/500000),(350683/1000000)),
    ((89507/100000),(1)),
    ((74339/500000),(10771/40000)),
    ((131701/200000),(35581/40000)),
    ((26273/31250),(1)),
    ((512709/1000000),(784587/1000000)),
    ((172043/250000),(218197/250000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨8,2,false,(401987/500000)⟩,
    ⟨8,3,true,(251253/500000)⟩,
    ⟨8,8,true,(949129/1000000)⟩,
    ⟨9,3,false,(302757/500000)⟩,
    ⟨9,4,false,(65743/200000)⟩,
    ⟨9,10,true,(371543/500000)⟩,
    ⟨9,11,true,(227727/250000)⟩,
    ⟨10,12,true,(578309/1000000)⟩]

def state8 : Box := [((107419/250000),(623103/1000000)),
    ((45569/250000),(90007/250000)),
    ((737161/1000000),(401987/500000)),
    ((251253/500000),(302757/500000)),
    ((45569/250000),(65743/200000)),
    ((839573/1000000),(939889/1000000)),
    ((203911/1000000),(59749/125000)),
    ((74339/500000),(350683/1000000)),
    ((949129/1000000),(1)),
    ((74339/500000),(10771/40000)),
    ((371543/500000),(35581/40000)),
    ((227727/250000),(1)),
    ((578309/1000000),(784587/1000000)),
    ((172043/250000),(218197/250000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨10,13,true,(747291/1000000)⟩,
    ⟨11,10,false,(420177/500000)⟩,
    ⟨12,12,false,(45907/62500)⟩,
    ⟨13,5,false,(883357/1000000)⟩,
    ⟨14,13,false,(21467/25000)⟩,
    ⟨15,0,false,(302757/500000)⟩,
    ⟨16,1,false,(65743/200000)⟩,
    ⟨17,2,true,(784337/1000000)⟩]

def state9 : Box := [((107419/250000),(302757/500000)),
    ((45569/250000),(65743/200000)),
    ((784337/1000000),(401987/500000)),
    ((251253/500000),(302757/500000)),
    ((45569/250000),(65743/200000)),
    ((839573/1000000),(883357/1000000)),
    ((203911/1000000),(59749/125000)),
    ((74339/500000),(350683/1000000)),
    ((949129/1000000),(1)),
    ((74339/500000),(10771/40000)),
    ((371543/500000),(420177/500000)),
    ((227727/250000),(1)),
    ((578309/1000000),(45907/62500)),
    ((747291/1000000),(21467/25000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨17,5,true,(861781/1000000)⟩,
    ⟨18,2,false,(398213/500000)⟩,
    ⟨18,3,true,(289953/500000)⟩,
    ⟨18,9,false,(87143/500000)⟩,
    ⟨0,0,true,(227143/500000)⟩,
    ⟨1,0,false,(300219/500000)⟩,
    ⟨1,1,true,(216747/1000000)⟩,
    ⟨2,6,true,(245043/1000000)⟩]

def state10 : Box := [((227143/500000),(300219/500000)),
    ((216747/1000000),(65743/200000)),
    ((784337/1000000),(398213/500000)),
    ((289953/500000),(302757/500000)),
    ((45569/250000),(65743/200000)),
    ((861781/1000000),(883357/1000000)),
    ((245043/1000000),(59749/125000)),
    ((74339/500000),(350683/1000000)),
    ((949129/1000000),(1)),
    ((74339/500000),(87143/500000)),
    ((371543/500000),(420177/500000)),
    ((227727/250000),(1)),
    ((578309/1000000),(45907/62500)),
    ((747291/1000000),(21467/25000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨3,6,false,(111083/250000)⟩,
    ⟨3,7,false,(11957/40000)⟩,
    ⟨4,4,true,(216747/1000000)⟩,
    ⟨6,7,true,(160433/1000000)⟩,
    ⟨7,1,false,(262821/1000000)⟩,
    ⟨7,9,true,(160433/1000000)⟩,
    ⟨8,2,false,(15821/20000)⟩,
    ⟨8,3,true,(591661/1000000)⟩]

def state11 : Box := [((227143/500000),(300219/500000)),
    ((216747/1000000),(262821/1000000)),
    ((784337/1000000),(15821/20000)),
    ((591661/1000000),(302757/500000)),
    ((216747/1000000),(65743/200000)),
    ((861781/1000000),(883357/1000000)),
    ((245043/1000000),(111083/250000)),
    ((160433/1000000),(11957/40000)),
    ((949129/1000000),(1)),
    ((160433/1000000),(87143/500000)),
    ((371543/500000),(420177/500000)),
    ((227727/250000),(1)),
    ((578309/1000000),(45907/62500)),
    ((747291/1000000),(21467/25000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨8,8,true,(497533/500000)⟩]

def state12 : Box := [((227143/500000),(300219/500000)),
    ((216747/1000000),(262821/1000000)),
    ((784337/1000000),(15821/20000)),
    ((591661/1000000),(302757/500000)),
    ((216747/1000000),(65743/200000)),
    ((861781/1000000),(883357/1000000)),
    ((245043/1000000),(111083/250000)),
    ((160433/1000000),(11957/40000)),
    ((497533/500000),(1)),
    ((160433/1000000),(87143/500000)),
    ((371543/500000),(420177/500000)),
    ((227727/250000),(1)),
    ((578309/1000000),(45907/62500)),
    ((747291/1000000),(21467/25000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def final : Box := state12

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context60.given) : Box.Holds initial phys := by
  have hs := Context60.facts_hold S ht hgiven
  have hstart := S.coarse_box false false true false ht (fun _ => Or.inl
      (Bracket.read_sound hs (b := (0,2,6)) (sg := false) (by decide +kernel))) (by intro h; cases h)
  have hs' : AllHold (SFact.Holds W) Context0.given := by
    have hc : Context0.given.all (Context60.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage1Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context60.given) : Box.Holds final phys := by
  have hs := Context60.facts_hold S ht hgiven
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
  exact h13

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context60.given) : False := by
  have hs := Context60.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor9.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor9_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage164Coordinates
