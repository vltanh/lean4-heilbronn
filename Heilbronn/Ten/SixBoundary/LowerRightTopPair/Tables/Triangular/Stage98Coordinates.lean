module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context35
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage97Coordinates

/-! The coordinate refinements of stage 98 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage98Coordinates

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

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage97Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor1.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-279/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-279/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor15 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor16 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor17 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor18 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor19 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor20 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor21 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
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
    factor17,
    factor18,
    factor19,
    factor20,
    factor21]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context35.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor21_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,4,true,(279/1000)⟩,
    ⟨9,6,false,(400021/1000000)⟩,
    ⟨12,3,false,(306519/500000)⟩,
    ⟨12,10,true,(757069/1000000)⟩,
    ⟨12,11,true,(160673/200000)⟩,
    ⟨13,12,true,(283483/500000)⟩,
    ⟨13,13,true,(674377/1000000)⟩,
    ⟨16,13,false,(871013/1000000)⟩]

def state0 : Box := [((3197/25000),(41107/62500)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((324991/500000),(1)),
    ((71019/500000),(400021/1000000)),
    ((72117/500000),(54013/100000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((283483/500000),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨17,0,false,(306519/500000)⟩,
    ⟨19,1,false,(393187/1000000)⟩,
    ⟨20,2,false,(80831/100000)⟩,
    ⟨20,9,false,(20499/50000)⟩,
    ⟨21,7,true,(37199/250000)⟩,
    ⟨0,0,true,(6627/50000)⟩,
    ⟨2,1,true,(107209/1000000)⟩,
    ⟨3,0,true,(19413/100000)⟩]

def state1 : Box := [((19413/100000),(306519/500000)),
    ((107209/1000000),(393187/1000000)),
    ((135501/250000),(80831/100000)),
    ((416403/1000000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((324991/500000),(1)),
    ((71019/500000),(400021/1000000)),
    ((37199/250000),(54013/100000)),
    ((762403/1000000),(1)),
    ((3197/25000),(20499/50000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((283483/500000),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨5,7,true,(26639/125000)⟩,
    ⟨6,7,false,(260019/500000)⟩,
    ⟨7,0,true,(11843/50000)⟩,
    ⟨7,7,false,(491197/1000000)⟩,
    ⟨8,9,true,(16581/125000)⟩,
    ⟨9,6,false,(181713/500000)⟩,
    ⟨10,6,true,(36887/250000)⟩,
    ⟨11,2,false,(100801/125000)⟩]

def state2 : Box := [((11843/50000),(306519/500000)),
    ((107209/1000000),(393187/1000000)),
    ((135501/250000),(100801/125000)),
    ((416403/1000000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((324991/500000),(1)),
    ((36887/250000),(181713/500000)),
    ((26639/125000),(491197/1000000)),
    ((762403/1000000),(1)),
    ((16581/125000),(20499/50000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((283483/500000),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨11,8,true,(792807/1000000)⟩,
    ⟨13,12,true,(37357/62500)⟩,
    ⟨18,5,true,(672121/1000000)⟩,
    ⟨19,3,true,(41667/100000)⟩,
    ⟨2,1,true,(15233/125000)⟩,
    ⟨5,7,true,(245439/1000000)⟩,
    ⟨7,0,true,(59519/200000)⟩,
    ⟨7,7,false,(245039/500000)⟩]

def state3 : Box := [((59519/200000),(306519/500000)),
    ((15233/125000),(393187/1000000)),
    ((135501/250000),(100801/125000)),
    ((41667/100000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((672121/1000000),(1)),
    ((36887/250000),(181713/500000)),
    ((245439/1000000),(245039/500000)),
    ((792807/1000000),(1)),
    ((16581/125000),(20499/50000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((37357/62500),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨8,9,true,(8491/62500)⟩,
    ⟨9,6,false,(181641/500000)⟩,
    ⟨10,6,true,(155141/1000000)⟩,
    ⟨11,2,false,(402553/500000)⟩,
    ⟨11,8,true,(198801/250000)⟩,
    ⟨12,4,false,(32607/62500)⟩,
    ⟨12,10,true,(94661/125000)⟩,
    ⟨12,11,true,(50227/62500)⟩]

def state4 : Box := [((59519/200000),(306519/500000)),
    ((15233/125000),(393187/1000000)),
    ((135501/250000),(402553/500000)),
    ((41667/100000),(306519/500000)),
    ((279/1000),(32607/62500)),
    ((672121/1000000),(1)),
    ((155141/1000000),(181641/500000)),
    ((245439/1000000),(245039/500000)),
    ((198801/250000),(1)),
    ((8491/62500),(20499/50000)),
    ((94661/125000),(1)),
    ((50227/62500),(1)),
    ((37357/62500),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨13,12,true,(298929/500000)⟩,
    ⟨13,13,true,(134917/200000)⟩,
    ⟨14,12,false,(840571/1000000)⟩,
    ⟨18,5,true,(84151/125000)⟩,
    ⟨19,3,true,(52953/125000)⟩,
    ⟨2,1,true,(66201/500000)⟩,
    ⟨5,7,true,(53943/200000)⟩,
    ⟨7,0,true,(335747/1000000)⟩]

def state5 : Box := [((335747/1000000),(306519/500000)),
    ((66201/500000),(393187/1000000)),
    ((135501/250000),(402553/500000)),
    ((52953/125000),(306519/500000)),
    ((279/1000),(32607/62500)),
    ((84151/125000),(1)),
    ((155141/1000000),(181641/500000)),
    ((53943/200000),(245039/500000)),
    ((198801/250000),(1)),
    ((8491/62500),(20499/50000)),
    ((94661/125000),(1)),
    ((50227/62500),(1)),
    ((298929/500000),(840571/1000000)),
    ((134917/200000),(871013/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨7,7,false,(61067/125000)⟩,
    ⟨8,9,true,(17281/125000)⟩,
    ⟨9,6,false,(362977/1000000)⟩,
    ⟨10,6,true,(80359/500000)⟩,
    ⟨11,2,false,(201031/250000)⟩,
    ⟨11,8,true,(796991/1000000)⟩,
    ⟨12,4,false,(515941/1000000)⟩,
    ⟨12,10,true,(763059/1000000)⟩]

def state6 : Box := [((335747/1000000),(306519/500000)),
    ((66201/500000),(393187/1000000)),
    ((135501/250000),(201031/250000)),
    ((52953/125000),(306519/500000)),
    ((279/1000),(515941/1000000)),
    ((84151/125000),(1)),
    ((80359/500000),(362977/1000000)),
    ((53943/200000),(61067/125000)),
    ((796991/1000000),(1)),
    ((17281/125000),(20499/50000)),
    ((763059/1000000),(1)),
    ((50227/62500),(1)),
    ((298929/500000),(840571/1000000)),
    ((134917/200000),(871013/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨12,11,true,(405293/500000)⟩,
    ⟨13,12,true,(120341/200000)⟩,
    ⟨13,13,true,(34003/50000)⟩,
    ⟨14,12,false,(838647/1000000)⟩,
    ⟨18,5,true,(67403/100000)⟩,
    ⟨19,3,true,(42877/100000)⟩,
    ⟨2,1,true,(70003/500000)⟩,
    ⟨4,5,true,(170677/250000)⟩]

def state7 : Box := [((335747/1000000),(306519/500000)),
    ((70003/500000),(393187/1000000)),
    ((135501/250000),(201031/250000)),
    ((42877/100000),(306519/500000)),
    ((279/1000),(515941/1000000)),
    ((170677/250000),(1)),
    ((80359/500000),(362977/1000000)),
    ((53943/200000),(61067/125000)),
    ((796991/1000000),(1)),
    ((17281/125000),(20499/50000)),
    ((763059/1000000),(1)),
    ((405293/500000),(1)),
    ((120341/200000),(838647/1000000)),
    ((34003/50000),(871013/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨5,7,true,(70621/250000)⟩,
    ⟨7,0,true,(88957/250000)⟩,
    ⟨7,7,false,(487403/1000000)⟩,
    ⟨8,9,true,(28007/200000)⟩,
    ⟨9,6,false,(180009/500000)⟩,
    ⟨10,6,true,(82383/500000)⟩,
    ⟨11,2,false,(100423/125000)⟩,
    ⟨11,8,true,(399163/500000)⟩]

def state8 : Box := [((88957/250000),(306519/500000)),
    ((70003/500000),(393187/1000000)),
    ((135501/250000),(100423/125000)),
    ((42877/100000),(306519/500000)),
    ((279/1000),(515941/1000000)),
    ((170677/250000),(1)),
    ((82383/500000),(180009/500000)),
    ((70621/250000),(487403/1000000)),
    ((399163/500000),(1)),
    ((28007/200000),(20499/50000)),
    ((763059/1000000),(1)),
    ((405293/500000),(1)),
    ((120341/200000),(838647/1000000)),
    ((34003/50000),(871013/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨12,4,false,(511581/1000000)⟩,
    ⟨12,10,true,(767419/1000000)⟩,
    ⟨12,11,true,(203933/250000)⟩,
    ⟨13,12,true,(151153/250000)⟩,
    ⟨13,13,true,(685593/1000000)⟩,
    ⟨14,12,false,(418597/500000)⟩,
    ⟨19,3,true,(432561/1000000)⟩,
    ⟨2,1,true,(144371/1000000)⟩]

def state9 : Box := [((88957/250000),(306519/500000)),
    ((144371/1000000),(393187/1000000)),
    ((135501/250000),(100423/125000)),
    ((432561/1000000),(306519/500000)),
    ((279/1000),(511581/1000000)),
    ((170677/250000),(1)),
    ((82383/500000),(180009/500000)),
    ((70621/250000),(487403/1000000)),
    ((399163/500000),(1)),
    ((28007/200000),(20499/50000)),
    ((767419/1000000),(1)),
    ((203933/250000),(1)),
    ((151153/250000),(418597/500000)),
    ((685593/1000000),(871013/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨4,5,true,(703109/1000000)⟩,
    ⟨5,7,true,(14553/50000)⟩,
    ⟨7,0,true,(184739/500000)⟩,
    ⟨7,7,false,(486581/1000000)⟩,
    ⟨8,9,true,(441/3125)⟩,
    ⟨9,6,false,(89449/250000)⟩,
    ⟨10,6,true,(83561/500000)⟩,
    ⟨11,2,false,(200733/250000)⟩]

def state10 : Box := [((184739/500000),(306519/500000)),
    ((144371/1000000),(393187/1000000)),
    ((135501/250000),(200733/250000)),
    ((432561/1000000),(306519/500000)),
    ((279/1000),(511581/1000000)),
    ((703109/1000000),(1)),
    ((83561/500000),(89449/250000)),
    ((14553/50000),(486581/1000000)),
    ((399163/500000),(1)),
    ((441/3125),(20499/50000)),
    ((767419/1000000),(1)),
    ((203933/250000),(1)),
    ((151153/250000),(418597/500000)),
    ((685593/1000000),(871013/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨11,8,true,(799137/1000000)⟩,
    ⟨12,4,false,(254159/500000)⟩,
    ⟨12,10,true,(385341/500000)⟩,
    ⟨12,11,true,(819523/1000000)⟩,
    ⟨13,12,true,(606787/1000000)⟩,
    ⟨13,13,true,(689679/1000000)⟩,
    ⟨14,12,false,(418053/500000)⟩,
    ⟨15,5,false,(997437/1000000)⟩]

def state11 : Box := [((184739/500000),(306519/500000)),
    ((144371/1000000),(393187/1000000)),
    ((135501/250000),(200733/250000)),
    ((432561/1000000),(306519/500000)),
    ((279/1000),(254159/500000)),
    ((703109/1000000),(997437/1000000)),
    ((83561/500000),(89449/250000)),
    ((14553/50000),(486581/1000000)),
    ((799137/1000000),(1)),
    ((441/3125),(20499/50000)),
    ((385341/500000),(1)),
    ((819523/1000000),(1)),
    ((606787/1000000),(418053/500000)),
    ((689679/1000000),(871013/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨18,2,true,(135849/250000)⟩,
    ⟨19,3,true,(434767/1000000)⟩,
    ⟨20,9,false,(409361/1000000)⟩]

def state12 : Box := [((184739/500000),(306519/500000)),
    ((144371/1000000),(393187/1000000)),
    ((135849/250000),(200733/250000)),
    ((434767/1000000),(306519/500000)),
    ((279/1000),(254159/500000)),
    ((703109/1000000),(997437/1000000)),
    ((83561/500000),(89449/250000)),
    ((14553/50000),(486581/1000000)),
    ((799137/1000000),(1)),
    ((441/3125),(409361/1000000)),
    ((385341/500000),(1)),
    ((819523/1000000),(1)),
    ((606787/1000000),(418053/500000)),
    ((689679/1000000),(871013/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def final : Box := state12

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context35.given) : Box.Holds initial phys := by
  have hs := Context35.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hc : Context34.given.all (Context35.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage97Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context35.given) : Box.Holds final phys := by
  have hs := Context35.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage98Coordinates
