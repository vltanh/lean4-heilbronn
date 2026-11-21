module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context8
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage15Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage15Areas

/-! The coordinate refinements of stage 16 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage16Coordinates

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
    ((255581/1000000),(685063/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage15Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor1.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor5.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor6.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor8.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-279/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,6,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor15 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor18 : Polynomial := [((1),[2,5,6]),
    ((-1),[1,5,6]),
    ((-93/1000),[2]),
    ((-93/1000),[1])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).1]

def factor19 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-140677/500000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context7.given := by
    have hn : Context7.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage15Areas.bound204 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at hv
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
    factor17,
    factor18,
    factor19]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,4,true,(279/1000)⟩,
    ⟨6,6,false,(409133/1000000)⟩,
    ⟨9,3,false,(306519/500000)⟩,
    ⟨9,10,true,(757069/1000000)⟩,
    ⟨9,11,true,(160673/200000)⟩,
    ⟨10,12,true,(283483/500000)⟩,
    ⟨10,13,true,(674377/1000000)⟩,
    ⟨12,7,false,(656327/1000000)⟩]

def state0 : Box := [((3197/25000),(332709/500000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((324991/500000),(1)),
    ((120273/1000000),(409133/1000000)),
    ((255581/1000000),(656327/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((283483/500000),(210161/250000)),
    ((674377/1000000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨13,13,false,(871013/1000000)⟩,
    ⟨14,0,false,(306519/500000)⟩,
    ⟨16,1,false,(393187/1000000)⟩,
    ⟨17,2,false,(80831/100000)⟩,
    ⟨17,9,false,(20499/50000)⟩,
    ⟨18,6,true,(121267/1000000)⟩,
    ⟨19,7,false,(652791/1000000)⟩,
    ⟨0,0,true,(6627/50000)⟩]

def state1 : Box := [((6627/50000),(306519/500000)),
    ((26659/250000),(393187/1000000)),
    ((135501/250000),(80831/100000)),
    ((416403/1000000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((324991/500000),(1)),
    ((121267/1000000),(409133/1000000)),
    ((255581/1000000),(652791/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(20499/50000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((283483/500000),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨2,1,true,(107209/1000000)⟩,
    ⟨3,7,true,(259963/1000000)⟩,
    ⟨4,7,false,(635167/1000000)⟩,
    ⟨5,9,true,(16581/125000)⟩,
    ⟨6,6,false,(381961/1000000)⟩,
    ⟨7,6,true,(132113/1000000)⟩,
    ⟨8,2,false,(100801/125000)⟩,
    ⟨8,8,true,(792807/1000000)⟩]

def state2 : Box := [((6627/50000),(306519/500000)),
    ((107209/1000000),(393187/1000000)),
    ((135501/250000),(100801/125000)),
    ((416403/1000000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((324991/500000),(1)),
    ((132113/1000000),(381961/1000000)),
    ((259963/1000000),(635167/1000000)),
    ((792807/1000000),(1)),
    ((16581/125000),(20499/50000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((283483/500000),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨10,12,true,(37357/62500)⟩,
    ⟨15,5,true,(672121/1000000)⟩,
    ⟨16,3,true,(41667/100000)⟩,
    ⟨0,0,true,(133009/1000000)⟩,
    ⟨2,1,true,(107267/1000000)⟩,
    ⟨3,7,true,(65871/250000)⟩,
    ⟨4,7,false,(622301/1000000)⟩,
    ⟨5,9,true,(6651/50000)⟩]

def state3 : Box := [((133009/1000000),(306519/500000)),
    ((107267/1000000),(393187/1000000)),
    ((135501/250000),(100801/125000)),
    ((41667/100000),(306519/500000)),
    ((279/1000),(521931/1000000)),
    ((672121/1000000),(1)),
    ((132113/1000000),(381961/1000000)),
    ((65871/250000),(622301/1000000)),
    ((792807/1000000),(1)),
    ((6651/50000),(20499/50000)),
    ((757069/1000000),(1)),
    ((160673/200000),(1)),
    ((37357/62500),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,false,(76061/200000)⟩,
    ⟨7,6,true,(66757/500000)⟩,
    ⟨8,2,false,(403129/500000)⟩,
    ⟨8,8,true,(158617/200000)⟩,
    ⟨9,4,false,(32607/62500)⟩,
    ⟨9,10,true,(94661/125000)⟩,
    ⟨9,11,true,(50227/62500)⟩,
    ⟨10,12,true,(298929/500000)⟩]

def state4 : Box := [((133009/1000000),(306519/500000)),
    ((107267/1000000),(393187/1000000)),
    ((135501/250000),(403129/500000)),
    ((41667/100000),(306519/500000)),
    ((279/1000),(32607/62500)),
    ((672121/1000000),(1)),
    ((66757/500000),(76061/200000)),
    ((65871/250000),(622301/1000000)),
    ((158617/200000),(1)),
    ((6651/50000),(20499/50000)),
    ((94661/125000),(1)),
    ((50227/62500),(1)),
    ((298929/500000),(210161/250000)),
    ((674377/1000000),(871013/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨10,13,true,(134917/200000)⟩,
    ⟨11,12,false,(840571/1000000)⟩,
    ⟨15,5,true,(336123/500000)⟩,
    ⟨16,3,true,(416697/1000000)⟩,
    ⟨0,0,true,(16631/125000)⟩,
    ⟨2,1,true,(13409/125000)⟩,
    ⟨3,0,false,(299203/500000)⟩,
    ⟨3,7,true,(263919/1000000)⟩]

def state5 : Box := [((16631/125000),(299203/500000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(403129/500000)),
    ((416697/1000000),(306519/500000)),
    ((279/1000),(32607/62500)),
    ((336123/500000),(1)),
    ((66757/500000),(76061/200000)),
    ((263919/1000000),(622301/1000000)),
    ((158617/200000),(1)),
    ((6651/50000),(20499/50000)),
    ((94661/125000),(1)),
    ((50227/62500),(1)),
    ((298929/500000),(840571/1000000)),
    ((134917/200000),(871013/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨4,7,false,(30813/50000)⟩,
    ⟨5,9,true,(133049/1000000)⟩,
    ⟨6,6,false,(5928/15625)⟩,
    ⟨7,6,true,(33541/250000)⟩,
    ⟨8,2,false,(403123/500000)⟩,
    ⟨8,8,true,(793107/1000000)⟩,
    ⟨9,4,false,(52169/100000)⟩,
    ⟨9,10,true,(75731/100000)⟩]

def state6 : Box := [((16631/125000),(299203/500000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(403123/500000)),
    ((416697/1000000),(306519/500000)),
    ((279/1000),(52169/100000)),
    ((336123/500000),(1)),
    ((33541/250000),(5928/15625)),
    ((263919/1000000),(30813/50000)),
    ((793107/1000000),(1)),
    ((133049/1000000),(20499/50000)),
    ((75731/100000),(1)),
    ((50227/62500),(1)),
    ((298929/500000),(840571/1000000)),
    ((134917/200000),(871013/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨9,11,true,(803659/1000000)⟩,
    ⟨10,12,true,(597873/1000000)⟩,
    ⟨10,13,true,(134933/200000)⟩,
    ⟨11,12,false,(210141/250000)⟩,
    ⟨15,5,true,(10504/15625)⟩,
    ⟨16,3,true,(4167/10000)⟩,
    ⟨0,0,true,(33263/250000)⟩,
    ⟨3,0,false,(588403/1000000)⟩]

def state7 : Box := [((33263/250000),(588403/1000000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(403123/500000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(52169/100000)),
    ((10504/15625),(1)),
    ((33541/250000),(5928/15625)),
    ((263919/1000000),(30813/50000)),
    ((793107/1000000),(1)),
    ((133049/1000000),(20499/50000)),
    ((75731/100000),(1)),
    ((803659/1000000),(1)),
    ((597873/1000000),(210141/250000)),
    ((134933/200000),(871013/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨3,7,true,(264107/1000000)⟩,
    ⟨4,7,false,(153047/250000)⟩,
    ⟨5,9,true,(33263/250000)⟩,
    ⟨6,6,false,(75771/200000)⟩,
    ⟨7,6,true,(134601/1000000)⟩,
    ⟨8,2,false,(161249/200000)⟩,
    ⟨8,8,true,(793109/1000000)⟩,
    ⟨9,4,false,(521687/1000000)⟩]

def state8 : Box := [((33263/250000),(588403/1000000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((10504/15625),(1)),
    ((134601/1000000),(75771/200000)),
    ((264107/1000000),(153047/250000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((75731/100000),(1)),
    ((803659/1000000),(1)),
    ((597873/1000000),(210141/250000)),
    ((134933/200000),(871013/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨9,10,true,(757313/1000000)⟩,
    ⟨9,11,true,(401831/500000)⟩,
    ⟨10,12,true,(298937/500000)⟩,
    ⟨10,13,true,(674673/1000000)⟩,
    ⟨11,12,false,(840563/1000000)⟩,
    ⟨15,5,true,(672257/1000000)⟩,
    ⟨3,0,false,(581699/1000000)⟩,
    ⟨3,7,true,(264231/1000000)⟩]

def state9 : Box := [((33263/250000),(581699/1000000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((134601/1000000),(75771/200000)),
    ((264231/1000000),(153047/250000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((298937/500000),(840563/1000000)),
    ((674673/1000000),(871013/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨4,7,false,(304739/500000)⟩,
    ⟨6,6,false,(75701/200000)⟩,
    ⟨7,6,true,(33723/250000)⟩,
    ⟨10,13,true,(337337/500000)⟩]

def state10 : Box := [((33263/250000),(581699/1000000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((33723/250000),(75701/200000)),
    ((264231/1000000),(304739/500000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((298937/500000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def final : Box := state10

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds initial phys := by
  have hs := Context8.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context7.given := by
    have hc : Context7.given.all (Context8.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage15Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds final phys := by
  have hs := Context8.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage16Coordinates
