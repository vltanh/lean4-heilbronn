module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context36
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage98Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage98Areas

/-! The coordinate refinements of stage 99 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage99Coordinates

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

def initial : Box := [((184739/500000),(306519/500000)),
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

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage98Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-279/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor5.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor6.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor8.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor12.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor13.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor14.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor16 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor17.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor19 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor20 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-340061/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context35.given := by
    have hn : Context35.given.all (Context36.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage98Areas.bound1205 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor21 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-160767/500000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context35.given := by
    have hn : Context35.given.all (Context36.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage98Areas.bound935 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hv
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
    factor19,
    factor20,
    factor21]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context36.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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

def cuts0 : List Cut := [⟨0,1,true,(74049/500000)⟩,
    ⟨2,5,true,(358477/500000)⟩,
    ⟨3,7,true,(297343/1000000)⟩,
    ⟨4,0,true,(379747/1000000)⟩,
    ⟨4,7,false,(243/500)⟩,
    ⟨5,9,true,(7101/50000)⟩,
    ⟨6,6,false,(356141/1000000)⟩,
    ⟨7,6,true,(21147/125000)⟩]

def state0 : Box := [((379747/1000000),(306519/500000)),
    ((74049/500000),(393187/1000000)),
    ((135849/250000),(200733/250000)),
    ((434767/1000000),(306519/500000)),
    ((279/1000),(254159/500000)),
    ((358477/500000),(997437/1000000)),
    ((21147/125000),(356141/1000000)),
    ((297343/1000000),(243/500)),
    ((799137/1000000),(1)),
    ((7101/50000),(409361/1000000)),
    ((385341/500000),(1)),
    ((819523/1000000),(1)),
    ((606787/1000000),(418053/500000)),
    ((689679/1000000),(871013/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨8,2,false,(200639/250000)⟩,
    ⟨8,8,true,(800879/1000000)⟩,
    ⟨9,4,false,(506399/1000000)⟩,
    ⟨9,10,true,(772601/1000000)⟩,
    ⟨9,11,true,(821729/1000000)⟩,
    ⟨10,12,true,(608067/1000000)⟩,
    ⟨10,13,true,(8653/12500)⟩,
    ⟨12,12,false,(835467/1000000)⟩]

def state1 : Box := [((379747/1000000),(306519/500000)),
    ((74049/500000),(393187/1000000)),
    ((135849/250000),(200639/250000)),
    ((434767/1000000),(306519/500000)),
    ((279/1000),(506399/1000000)),
    ((358477/500000),(997437/1000000)),
    ((21147/125000),(356141/1000000)),
    ((297343/1000000),(243/500)),
    ((800879/1000000),(1)),
    ((7101/50000),(409361/1000000)),
    ((772601/1000000),(1)),
    ((821729/1000000),(1)),
    ((608067/1000000),(835467/1000000)),
    ((8653/12500),(871013/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,5,false,(497241/500000)⟩,
    ⟨16,2,true,(545011/1000000)⟩,
    ⟨17,3,true,(436669/1000000)⟩,
    ⟨18,9,false,(204319/500000)⟩,
    ⟨19,0,false,(152887/250000)⟩,
    ⟨21,4,true,(146623/500000)⟩,
    ⟨0,1,true,(37821/250000)⟩,
    ⟨2,5,true,(363693/500000)⟩]

def state2 : Box := [((379747/1000000),(152887/250000)),
    ((37821/250000),(393187/1000000)),
    ((545011/1000000),(200639/250000)),
    ((436669/1000000),(306519/500000)),
    ((146623/500000),(506399/1000000)),
    ((363693/500000),(497241/500000)),
    ((21147/125000),(356141/1000000)),
    ((297343/1000000),(243/500)),
    ((800879/1000000),(1)),
    ((7101/50000),(204319/500000)),
    ((772601/1000000),(1)),
    ((821729/1000000),(1)),
    ((608067/1000000),(835467/1000000)),
    ((8653/12500),(871013/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨3,7,true,(302237/1000000)⟩,
    ⟨4,0,true,(24239/62500)⟩,
    ⟨4,7,false,(484221/1000000)⟩,
    ⟨5,9,true,(142797/1000000)⟩,
    ⟨6,6,false,(355007/1000000)⟩,
    ⟨7,6,true,(85569/500000)⟩,
    ⟨8,2,false,(80223/100000)⟩,
    ⟨8,8,true,(100337/125000)⟩]

def state3 : Box := [((24239/62500),(152887/250000)),
    ((37821/250000),(393187/1000000)),
    ((545011/1000000),(80223/100000)),
    ((436669/1000000),(306519/500000)),
    ((146623/500000),(506399/1000000)),
    ((363693/500000),(497241/500000)),
    ((85569/500000),(355007/1000000)),
    ((302237/1000000),(484221/1000000)),
    ((100337/125000),(1)),
    ((142797/1000000),(204319/500000)),
    ((772601/1000000),(1)),
    ((821729/1000000),(1)),
    ((608067/1000000),(835467/1000000)),
    ((8653/12500),(871013/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨9,3,false,(302619/500000)⟩,
    ⟨9,4,false,(126183/250000)⟩,
    ⟨9,10,true,(394257/500000)⟩,
    ⟨9,11,true,(831431/1000000)⟩,
    ⟨10,12,true,(310081/500000)⟩,
    ⟨10,13,true,(3497/5000)⟩,
    ⟨12,12,false,(834911/1000000)⟩,
    ⟨13,5,false,(492007/500000)⟩]

def state4 : Box := [((24239/62500),(152887/250000)),
    ((37821/250000),(393187/1000000)),
    ((545011/1000000),(80223/100000)),
    ((436669/1000000),(302619/500000)),
    ((146623/500000),(126183/250000)),
    ((363693/500000),(492007/500000)),
    ((85569/500000),(355007/1000000)),
    ((302237/1000000),(484221/1000000)),
    ((100337/125000),(1)),
    ((142797/1000000),(204319/500000)),
    ((394257/500000),(1)),
    ((831431/1000000),(1)),
    ((310081/500000),(834911/1000000)),
    ((3497/5000),(871013/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨14,13,false,(868413/1000000)⟩,
    ⟨15,0,false,(302619/500000)⟩,
    ⟨16,2,true,(550809/1000000)⟩,
    ⟨17,1,false,(192683/500000)⟩,
    ⟨17,3,true,(438309/1000000)⟩,
    ⟨18,2,false,(399447/500000)⟩,
    ⟨18,9,false,(1991/5000)⟩,
    ⟨19,0,false,(602583/1000000)⟩]

def state5 : Box := [((24239/62500),(602583/1000000)),
    ((37821/250000),(192683/500000)),
    ((550809/1000000),(399447/500000)),
    ((438309/1000000),(302619/500000)),
    ((146623/500000),(126183/250000)),
    ((363693/500000),(492007/500000)),
    ((85569/500000),(355007/1000000)),
    ((302237/1000000),(484221/1000000)),
    ((100337/125000),(1)),
    ((142797/1000000),(1991/5000)),
    ((394257/500000),(1)),
    ((831431/1000000),(1)),
    ((310081/500000),(834911/1000000)),
    ((3497/5000),(868413/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨21,4,true,(29761/100000)⟩,
    ⟨0,1,true,(15599/100000)⟩,
    ⟨2,5,true,(23033/31250)⟩,
    ⟨3,7,true,(153353/500000)⟩,
    ⟨4,0,true,(25001/62500)⟩,
    ⟨4,7,false,(237303/500000)⟩,
    ⟨5,9,true,(9041/62500)⟩,
    ⟨6,6,false,(174509/500000)⟩]

def state6 : Box := [((25001/62500),(602583/1000000)),
    ((15599/100000),(192683/500000)),
    ((550809/1000000),(399447/500000)),
    ((438309/1000000),(302619/500000)),
    ((29761/100000),(126183/250000)),
    ((23033/31250),(492007/500000)),
    ((85569/500000),(174509/500000)),
    ((153353/500000),(237303/500000)),
    ((100337/125000),(1)),
    ((9041/62500),(1991/5000)),
    ((394257/500000),(1)),
    ((831431/1000000),(1)),
    ((310081/500000),(834911/1000000)),
    ((3497/5000),(868413/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨7,6,true,(5477/31250)⟩,
    ⟨8,2,false,(399041/500000)⟩,
    ⟨8,8,true,(811827/1000000)⟩,
    ⟨9,3,false,(120557/200000)⟩,
    ⟨9,4,false,(251643/500000)⟩,
    ⟨9,10,true,(198581/250000)⟩,
    ⟨9,11,true,(208881/250000)⟩,
    ⟨10,12,true,(627729/1000000)⟩]

def state7 : Box := [((25001/62500),(602583/1000000)),
    ((15599/100000),(192683/500000)),
    ((550809/1000000),(399041/500000)),
    ((438309/1000000),(120557/200000)),
    ((29761/100000),(251643/500000)),
    ((23033/31250),(492007/500000)),
    ((5477/31250),(174509/500000)),
    ((153353/500000),(237303/500000)),
    ((811827/1000000),(1)),
    ((9041/62500),(1991/5000)),
    ((198581/250000),(1)),
    ((208881/250000),(1)),
    ((627729/1000000),(834911/1000000)),
    ((3497/5000),(868413/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,13,true,(702733/1000000)⟩,
    ⟨12,12,false,(834429/1000000)⟩,
    ⟨13,5,false,(489711/500000)⟩,
    ⟨14,13,false,(173519/200000)⟩,
    ⟨16,2,true,(553391/1000000)⟩,
    ⟨17,1,false,(76573/200000)⟩,
    ⟨17,3,true,(440753/1000000)⟩,
    ⟨18,2,false,(797001/1000000)⟩]

def state8 : Box := [((25001/62500),(602583/1000000)),
    ((15599/100000),(76573/200000)),
    ((553391/1000000),(797001/1000000)),
    ((440753/1000000),(120557/200000)),
    ((29761/100000),(251643/500000)),
    ((23033/31250),(489711/500000)),
    ((5477/31250),(174509/500000)),
    ((153353/500000),(237303/500000)),
    ((811827/1000000),(1)),
    ((9041/62500),(1991/5000)),
    ((198581/250000),(1)),
    ((208881/250000),(1)),
    ((627729/1000000),(834429/1000000)),
    ((702733/1000000),(173519/200000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨18,9,false,(7891/20000)⟩,
    ⟨19,0,false,(592859/1000000)⟩,
    ⟨21,4,true,(149827/500000)⟩,
    ⟨0,1,true,(160509/1000000)⟩,
    ⟨2,5,true,(375039/500000)⟩,
    ⟨3,7,true,(39473/125000)⟩,
    ⟨4,0,true,(12869/31250)⟩,
    ⟨4,7,false,(465103/1000000)⟩]

def state9 : Box := [((12869/31250),(592859/1000000)),
    ((160509/1000000),(76573/200000)),
    ((553391/1000000),(797001/1000000)),
    ((440753/1000000),(120557/200000)),
    ((149827/500000),(251643/500000)),
    ((375039/500000),(489711/500000)),
    ((5477/31250),(174509/500000)),
    ((39473/125000),(465103/1000000)),
    ((811827/1000000),(1)),
    ((9041/62500),(7891/20000)),
    ((198581/250000),(1)),
    ((208881/250000),(1)),
    ((627729/1000000),(834429/1000000)),
    ((702733/1000000),(173519/200000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨5,9,true,(146113/1000000)⟩,
    ⟨6,6,false,(172937/500000)⟩,
    ⟨7,6,true,(179241/1000000)⟩,
    ⟨8,2,false,(796353/1000000)⟩,
    ⟨8,8,true,(815931/1000000)⟩,
    ⟨9,3,false,(300813/500000)⟩,
    ⟨9,4,false,(100223/200000)⟩,
    ⟨9,10,true,(798539/1000000)⟩]

def state10 : Box := [((12869/31250),(592859/1000000)),
    ((160509/1000000),(76573/200000)),
    ((553391/1000000),(796353/1000000)),
    ((440753/1000000),(300813/500000)),
    ((149827/500000),(100223/200000)),
    ((375039/500000),(489711/500000)),
    ((179241/1000000),(172937/500000)),
    ((39473/125000),(465103/1000000)),
    ((815931/1000000),(1)),
    ((146113/1000000),(7891/20000)),
    ((798539/1000000),(1)),
    ((208881/250000),(1)),
    ((627729/1000000),(834429/1000000)),
    ((702733/1000000),(173519/200000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,11,true,(839127/1000000)⟩,
    ⟨10,12,true,(7897/12500)⟩,
    ⟨10,13,true,(705757/1000000)⟩,
    ⟨11,8,false,(249227/250000)⟩,
    ⟨12,12,false,(166741/200000)⟩,
    ⟨13,5,false,(975177/1000000)⟩,
    ⟨14,13,false,(867209/1000000)⟩,
    ⟨16,2,true,(2779/5000)⟩]

def state11 : Box := [((12869/31250),(592859/1000000)),
    ((160509/1000000),(76573/200000)),
    ((2779/5000),(796353/1000000)),
    ((440753/1000000),(300813/500000)),
    ((149827/500000),(100223/200000)),
    ((375039/500000),(975177/1000000)),
    ((179241/1000000),(172937/500000)),
    ((39473/125000),(465103/1000000)),
    ((815931/1000000),(249227/250000)),
    ((146113/1000000),(7891/20000)),
    ((798539/1000000),(1)),
    ((839127/1000000),(1)),
    ((7897/12500),(166741/200000)),
    ((705757/1000000),(867209/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨17,1,false,(95419/250000)⟩,
    ⟨17,3,true,(709/1600)⟩,
    ⟨18,2,false,(159167/200000)⟩,
    ⟨18,9,false,(392261/1000000)⟩,
    ⟨19,0,false,(116709/200000)⟩,
    ⟨20,9,true,(18589/125000)⟩,
    ⟨21,4,true,(60299/200000)⟩,
    ⟨0,1,true,(82539/500000)⟩]

def state12 : Box := [((12869/31250),(116709/200000)),
    ((82539/500000),(95419/250000)),
    ((2779/5000),(159167/200000)),
    ((709/1600),(300813/500000)),
    ((60299/200000),(100223/200000)),
    ((375039/500000),(975177/1000000)),
    ((179241/1000000),(172937/500000)),
    ((39473/125000),(465103/1000000)),
    ((815931/1000000),(249227/250000)),
    ((18589/125000),(392261/1000000)),
    ((798539/1000000),(1)),
    ((839127/1000000),(1)),
    ((7897/12500),(166741/200000)),
    ((705757/1000000),(867209/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨2,5,true,(762383/1000000)⟩,
    ⟨3,7,true,(161433/500000)⟩,
    ⟨4,0,true,(26337/62500)⟩,
    ⟨4,7,false,(91173/200000)⟩,
    ⟨6,6,false,(549/1600)⟩,
    ⟨7,6,true,(45819/250000)⟩,
    ⟨8,2,false,(197639/250000)⟩,
    ⟨8,8,true,(820179/1000000)⟩]

def state13 : Box := [((26337/62500),(116709/200000)),
    ((82539/500000),(95419/250000)),
    ((2779/5000),(197639/250000)),
    ((709/1600),(300813/500000)),
    ((60299/200000),(100223/200000)),
    ((762383/1000000),(975177/1000000)),
    ((45819/250000),(549/1600)),
    ((161433/500000),(91173/200000)),
    ((820179/1000000),(249227/250000)),
    ((18589/125000),(392261/1000000)),
    ((798539/1000000),(1)),
    ((839127/1000000),(1)),
    ((7897/12500),(166741/200000)),
    ((705757/1000000),(867209/1000000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨8,9,false,(194037/500000)⟩,
    ⟨9,3,false,(9384/15625)⟩,
    ⟨9,4,false,(49899/100000)⟩,
    ⟨9,10,true,(160501/200000)⟩,
    ⟨9,11,true,(842549/1000000)⟩,
    ⟨10,12,true,(317531/500000)⟩,
    ⟨10,13,true,(708843/1000000)⟩,
    ⟨11,8,false,(990589/1000000)⟩]

def state14 : Box := [((26337/62500),(116709/200000)),
    ((82539/500000),(95419/250000)),
    ((2779/5000),(197639/250000)),
    ((709/1600),(9384/15625)),
    ((60299/200000),(49899/100000)),
    ((762383/1000000),(975177/1000000)),
    ((45819/250000),(549/1600)),
    ((161433/500000),(91173/200000)),
    ((820179/1000000),(990589/1000000)),
    ((18589/125000),(194037/500000)),
    ((160501/200000),(1)),
    ((842549/1000000),(1)),
    ((317531/500000),(166741/200000)),
    ((708843/1000000),(867209/1000000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨12,12,false,(832997/1000000)⟩,
    ⟨13,5,false,(121399/125000)⟩,
    ⟨14,13,false,(866859/1000000)⟩,
    ⟨16,2,true,(558081/1000000)⟩,
    ⟨17,1,false,(76119/200000)⟩,
    ⟨17,3,true,(8911/20000)⟩,
    ⟨19,0,false,(114553/200000)⟩,
    ⟨20,9,true,(165451/1000000)⟩]

def state15 : Box := [((26337/62500),(114553/200000)),
    ((82539/500000),(76119/200000)),
    ((558081/1000000),(197639/250000)),
    ((8911/20000),(9384/15625)),
    ((60299/200000),(49899/100000)),
    ((762383/1000000),(121399/125000)),
    ((45819/250000),(549/1600)),
    ((161433/500000),(91173/200000)),
    ((820179/1000000),(990589/1000000)),
    ((165451/1000000),(194037/500000)),
    ((160501/200000),(1)),
    ((842549/1000000),(1)),
    ((317531/500000),(832997/1000000)),
    ((708843/1000000),(866859/1000000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨21,4,true,(151563/500000)⟩,
    ⟨0,1,true,(2643/15625)⟩,
    ⟨1,6,true,(189561/1000000)⟩,
    ⟨2,5,true,(193577/250000)⟩,
    ⟨3,7,true,(328949/1000000)⟩,
    ⟨4,0,true,(215529/500000)⟩,
    ⟨4,7,false,(443539/1000000)⟩,
    ⟨6,6,false,(85027/250000)⟩]

def state16 : Box := [((215529/500000),(114553/200000)),
    ((2643/15625),(76119/200000)),
    ((558081/1000000),(197639/250000)),
    ((8911/20000),(9384/15625)),
    ((151563/500000),(49899/100000)),
    ((193577/250000),(121399/125000)),
    ((189561/1000000),(85027/250000)),
    ((328949/1000000),(443539/1000000)),
    ((820179/1000000),(990589/1000000)),
    ((165451/1000000),(194037/500000)),
    ((160501/200000),(1)),
    ((842549/1000000),(1)),
    ((317531/500000),(832997/1000000)),
    ((708843/1000000),(866859/1000000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨8,2,false,(773279/1000000)⟩,
    ⟨8,8,true,(33387/40000)⟩,
    ⟨8,9,false,(377341/1000000)⟩,
    ⟨9,3,false,(599641/1000000)⟩,
    ⟨9,4,false,(496799/1000000)⟩,
    ⟨9,10,true,(806327/1000000)⟩,
    ⟨9,11,true,(845909/1000000)⟩,
    ⟨10,12,true,(638201/1000000)⟩]

def state17 : Box := [((215529/500000),(114553/200000)),
    ((2643/15625),(76119/200000)),
    ((558081/1000000),(773279/1000000)),
    ((8911/20000),(599641/1000000)),
    ((151563/500000),(496799/1000000)),
    ((193577/250000),(121399/125000)),
    ((189561/1000000),(85027/250000)),
    ((328949/1000000),(443539/1000000)),
    ((33387/40000),(990589/1000000)),
    ((165451/1000000),(377341/1000000)),
    ((806327/1000000),(1)),
    ((845909/1000000),(1)),
    ((638201/1000000),(832997/1000000)),
    ((708843/1000000),(866859/1000000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨10,13,true,(355937/500000)⟩,
    ⟨11,8,false,(244437/250000)⟩,
    ⟨11,10,false,(31101/31250)⟩,
    ⟨12,12,false,(103747/125000)⟩,
    ⟨13,5,false,(483501/500000)⟩,
    ⟨14,13,false,(216407/250000)⟩,
    ⟨16,2,true,(560499/1000000)⟩,
    ⟨17,1,false,(379629/1000000)⟩]

def state18 : Box := [((215529/500000),(114553/200000)),
    ((2643/15625),(379629/1000000)),
    ((560499/1000000),(773279/1000000)),
    ((8911/20000),(599641/1000000)),
    ((151563/500000),(496799/1000000)),
    ((193577/250000),(483501/500000)),
    ((189561/1000000),(85027/250000)),
    ((328949/1000000),(443539/1000000)),
    ((33387/40000),(244437/250000)),
    ((165451/1000000),(377341/1000000)),
    ((806327/1000000),(31101/31250)),
    ((845909/1000000),(1)),
    ((638201/1000000),(103747/125000)),
    ((355937/500000),(216407/250000))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,3,true,(89547/200000)⟩,
    ⟨19,0,false,(110891/200000)⟩,
    ⟨20,9,true,(193961/1000000)⟩,
    ⟨21,4,true,(1523/5000)⟩]

def state19 : Box := [((215529/500000),(110891/200000)),
    ((2643/15625),(379629/1000000)),
    ((560499/1000000),(773279/1000000)),
    ((89547/200000),(599641/1000000)),
    ((1523/5000),(496799/1000000)),
    ((193577/250000),(483501/500000)),
    ((189561/1000000),(85027/250000)),
    ((328949/1000000),(443539/1000000)),
    ((33387/40000),(244437/250000)),
    ((193961/1000000),(377341/1000000)),
    ((806327/1000000),(31101/31250)),
    ((845909/1000000),(1)),
    ((638201/1000000),(103747/125000)),
    ((355937/500000),(216407/250000))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def final : Box := state19

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context36.given) : Box.Holds initial phys := by
  have hs := Context36.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context35.given := by
    have hc : Context35.given.all (Context36.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage98Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context36.given) : Box.Holds final phys := by
  have hs := Context36.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage99Coordinates
