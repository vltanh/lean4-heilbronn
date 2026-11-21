module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context45
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage120Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage120Areas

/-! The coordinate refinements of stage 121 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Coordinates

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
    ((17159/125000),(556689/1000000)),
    ((2761/12500),(292411/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(377839/1000000)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage120Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((-279/1000),[]),
    ((1),[4])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,4)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,1,4)) (t := (0,1,4))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor2 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor8.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor15.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-309859/1000000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context45.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context44.given := by
    have hn : Context44.given.all (Context45.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage120Areas.bound36 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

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
    (hs : AllHold (SFact.Holds W) Context45.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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

def cuts0 : List Cut := [⟨1,4,true,(279/1000)⟩,
    ⟨6,6,false,(402831/1000000)⟩,
    ⟨9,3,false,(306519/500000)⟩,
    ⟨9,10,true,(757069/1000000)⟩,
    ⟨9,11,true,(160673/200000)⟩,
    ⟨10,12,true,(283483/500000)⟩,
    ⟨10,13,true,(674377/1000000)⟩,
    ⟨12,13,false,(871013/1000000)⟩]

def state0 : Box := [((3197/25000),(332709/500000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((324991/500000),(1)),
    ((17159/125000),(402831/1000000)),
    ((2761/12500),(292411/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(377839/1000000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((283483/500000),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨13,0,false,(306519/500000)⟩,
    ⟨15,1,false,(393187/1000000)⟩,
    ⟨16,2,false,(80831/100000)⟩,
    ⟨17,9,false,(303179/1000000)⟩,
    ⟨0,0,true,(6627/50000)⟩,
    ⟨2,1,true,(107209/1000000)⟩,
    ⟨3,7,false,(260019/500000)⟩,
    ⟨4,7,true,(111831/500000)⟩]

def state1 : Box := [((6627/50000),(306519/500000)),
    ((107209/1000000),(393187/1000000)),
    ((135501/250000),(80831/100000)),
    ((416403/1000000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((324991/500000),(1)),
    ((17159/125000),(402831/1000000)),
    ((111831/500000),(260019/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(303179/1000000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((283483/500000),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨5,9,true,(16581/125000)⟩,
    ⟨6,6,false,(367139/1000000)⟩,
    ⟨7,6,true,(18057/125000)⟩,
    ⟨8,2,false,(100801/125000)⟩,
    ⟨8,8,true,(792807/1000000)⟩,
    ⟨10,12,true,(37357/62500)⟩,
    ⟨14,5,true,(672121/1000000)⟩,
    ⟨15,3,true,(41667/100000)⟩]

def state2 : Box := [((6627/50000),(306519/500000)),
    ((107209/1000000),(393187/1000000)),
    ((135501/250000),(100801/125000)),
    ((41667/100000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((672121/1000000),(1)),
    ((18057/125000),(367139/1000000)),
    ((111831/500000),(260019/500000)),
    ((792807/1000000),(1)),
    ((16581/125000),(303179/1000000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((37357/62500),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨0,0,true,(133009/1000000)⟩,
    ⟨2,1,true,(107267/1000000)⟩,
    ⟨3,0,true,(72363/500000)⟩,
    ⟨4,7,true,(233291/1000000)⟩,
    ⟨5,9,true,(6651/50000)⟩,
    ⟨7,6,true,(36121/250000)⟩,
    ⟨8,2,false,(403129/500000)⟩,
    ⟨8,8,true,(158617/200000)⟩]

def state3 : Box := [((72363/500000),(306519/500000)),
    ((107267/1000000),(393187/1000000)),
    ((135501/250000),(403129/500000)),
    ((41667/100000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((672121/1000000),(1)),
    ((36121/250000),(367139/1000000)),
    ((233291/1000000),(260019/500000)),
    ((158617/200000),(1)),
    ((6651/50000),(303179/1000000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((37357/62500),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨9,4,false,(32607/62500)⟩,
    ⟨9,10,true,(94661/125000)⟩,
    ⟨9,11,true,(50227/62500)⟩,
    ⟨10,12,true,(298929/500000)⟩,
    ⟨10,13,true,(134917/200000)⟩,
    ⟨11,12,false,(840571/1000000)⟩,
    ⟨14,5,true,(336123/500000)⟩,
    ⟨15,3,true,(416697/1000000)⟩]

def state4 : Box := [((72363/500000),(306519/500000)),
    ((107267/1000000),(393187/1000000)),
    ((135501/250000),(403129/500000)),
    ((416697/1000000),(306519/500000)),
    ((279/1000),(32607/62500)),
    ((336123/500000),(1)),
    ((36121/250000),(367139/1000000)),
    ((233291/1000000),(260019/500000)),
    ((158617/200000),(1)),
    ((6651/50000),(303179/1000000)),
    ((94661/125000),(1)),
    ((50227/62500),(1)),
    ((298929/500000),(840571/1000000)),
    ((134917/200000),(871013/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨2,1,true,(108737/1000000)⟩,
    ⟨3,0,true,(159941/1000000)⟩,
    ⟨4,7,true,(243057/1000000)⟩,
    ⟨5,9,true,(133329/1000000)⟩,
    ⟨6,6,false,(14681/40000)⟩,
    ⟨7,6,true,(145189/1000000)⟩,
    ⟨8,2,false,(806133/1000000)⟩,
    ⟨8,8,true,(198329/250000)⟩]

def state5 : Box := [((159941/1000000),(306519/500000)),
    ((108737/1000000),(393187/1000000)),
    ((135501/250000),(806133/1000000)),
    ((416697/1000000),(306519/500000)),
    ((279/1000),(32607/62500)),
    ((336123/500000),(1)),
    ((145189/1000000),(14681/40000)),
    ((243057/1000000),(260019/500000)),
    ((198329/250000),(1)),
    ((133329/1000000),(303179/1000000)),
    ((94661/125000),(1)),
    ((50227/62500),(1)),
    ((298929/500000),(840571/1000000)),
    ((134917/200000),(871013/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨9,4,false,(52169/100000)⟩,
    ⟨9,10,true,(75731/100000)⟩,
    ⟨9,11,true,(803659/1000000)⟩,
    ⟨10,12,true,(597873/1000000)⟩,
    ⟨10,13,true,(134933/200000)⟩,
    ⟨11,12,false,(210141/250000)⟩,
    ⟨14,5,true,(13447/20000)⟩,
    ⟨15,3,true,(83477/200000)⟩]

def state6 : Box := [((159941/1000000),(306519/500000)),
    ((108737/1000000),(393187/1000000)),
    ((135501/250000),(806133/1000000)),
    ((83477/200000),(306519/500000)),
    ((279/1000),(52169/100000)),
    ((13447/20000),(1)),
    ((145189/1000000),(14681/40000)),
    ((243057/1000000),(260019/500000)),
    ((198329/250000),(1)),
    ((133329/1000000),(303179/1000000)),
    ((75731/100000),(1)),
    ((803659/1000000),(1)),
    ((597873/1000000),(210141/250000)),
    ((134933/200000),(871013/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨2,1,true,(55353/500000)⟩,
    ⟨3,0,true,(175451/1000000)⟩,
    ⟨4,7,true,(252991/1000000)⟩,
    ⟨5,9,true,(13373/100000)⟩,
    ⟨6,6,false,(183507/500000)⟩,
    ⟨7,6,true,(73067/500000)⟩,
    ⟨8,2,false,(805971/1000000)⟩,
    ⟨8,8,true,(49601/62500)⟩]

def state7 : Box := [((175451/1000000),(306519/500000)),
    ((55353/500000),(393187/1000000)),
    ((135501/250000),(805971/1000000)),
    ((83477/200000),(306519/500000)),
    ((279/1000),(52169/100000)),
    ((13447/20000),(1)),
    ((73067/500000),(183507/500000)),
    ((252991/1000000),(260019/500000)),
    ((49601/62500),(1)),
    ((13373/100000),(303179/1000000)),
    ((75731/100000),(1)),
    ((803659/1000000),(1)),
    ((597873/1000000),(210141/250000)),
    ((134933/200000),(871013/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨9,4,false,(4169/8000)⟩,
    ⟨9,10,true,(6063/8000)⟩,
    ⟨9,11,true,(804347/1000000)⟩,
    ⟨10,12,true,(598249/1000000)⟩,
    ⟨10,13,true,(675207/1000000)⟩,
    ⟨11,12,false,(6723/8000)⟩,
    ⟨14,5,true,(134497/200000)⟩,
    ⟨15,3,true,(418309/1000000)⟩]

def state8 : Box := [((175451/1000000),(306519/500000)),
    ((55353/500000),(393187/1000000)),
    ((135501/250000),(805971/1000000)),
    ((418309/1000000),(306519/500000)),
    ((279/1000),(4169/8000)),
    ((134497/200000),(1)),
    ((73067/500000),(183507/500000)),
    ((252991/1000000),(260019/500000)),
    ((49601/62500),(1)),
    ((13373/100000),(303179/1000000)),
    ((6063/8000),(1)),
    ((804347/1000000),(1)),
    ((598249/1000000),(6723/8000)),
    ((675207/1000000),(871013/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨2,1,true,(28197/250000)⟩,
    ⟨3,0,true,(191153/1000000)⟩,
    ⟨4,7,true,(263077/1000000)⟩,
    ⟨5,9,true,(134163/1000000)⟩,
    ⟨6,6,false,(1146/3125)⟩,
    ⟨7,6,true,(147133/1000000)⟩,
    ⟨8,2,false,(161159/200000)⟩,
    ⟨8,8,true,(793939/1000000)⟩]

def state9 : Box := [((191153/1000000),(306519/500000)),
    ((28197/250000),(393187/1000000)),
    ((135501/250000),(161159/200000)),
    ((418309/1000000),(306519/500000)),
    ((279/1000),(4169/8000)),
    ((134497/200000),(1)),
    ((147133/1000000),(1146/3125)),
    ((263077/1000000),(260019/500000)),
    ((793939/1000000),(1)),
    ((134163/1000000),(303179/1000000)),
    ((6063/8000),(1)),
    ((804347/1000000),(1)),
    ((598249/1000000),(6723/8000)),
    ((675207/1000000),(871013/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨9,4,false,(130091/250000)⟩,
    ⟨9,10,true,(189659/250000)⟩,
    ⟨9,11,true,(805271/1000000)⟩,
    ⟨10,12,true,(149689/250000)⟩,
    ⟨10,13,true,(676079/1000000)⟩,
    ⟨11,12,false,(420061/500000)⟩,
    ⟨14,5,true,(84079/125000)⟩,
    ⟨15,3,true,(41929/100000)⟩]

def state10 : Box := [((191153/1000000),(306519/500000)),
    ((28197/250000),(393187/1000000)),
    ((135501/250000),(161159/200000)),
    ((41929/100000),(306519/500000)),
    ((279/1000),(130091/250000)),
    ((84079/125000),(1)),
    ((147133/1000000),(1146/3125)),
    ((263077/1000000),(260019/500000)),
    ((793939/1000000),(1)),
    ((134163/1000000),(303179/1000000)),
    ((189659/250000),(1)),
    ((805271/1000000),(1)),
    ((149689/250000),(420061/500000)),
    ((676079/1000000),(871013/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def final : Box := state10

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context45.given) : Box.Holds initial phys := by
  have hs := Context45.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context44.given := by
    have hc : Context44.given.all (Context45.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage120Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context45.given) : Box.Holds final phys := by
  have hs := Context45.facts_hold S ht hgiven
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
  exact h11

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Coordinates
