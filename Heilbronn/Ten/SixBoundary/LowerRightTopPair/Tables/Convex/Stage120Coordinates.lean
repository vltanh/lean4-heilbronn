module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage119Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage119Areas

/-! The coordinate refinements of stage 120 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage120Coordinates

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

def initial : Box := [((175591/1000000),(57953/100000)),
    ((7209/62500),(32/125)),
    ((276119/500000),(789367/1000000)),
    ((212251/500000),(289749/500000)),
    ((7209/62500),(176841/500000)),
    ((686617/1000000),(981467/1000000)),
    ((26043/125000),(493673/1000000)),
    ((62501/250000),(60819/125000)),
    ((819141/1000000),(1)),
    ((34493/250000),(52987/200000)),
    ((258291/500000),(472323/500000)),
    ((594367/1000000),(34033/40000)),
    ((68923/200000),(73877/100000)),
    ((757569/1000000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage119Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor7.eval phys := by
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((-175235299803/250000000000),[4,13]),
    ((-80514700197/250000000000),[2,13]),
    ((175235299803/250000000000),[12]),
    ((80514700197/250000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (175235299803/250000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (175235299803/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 8) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (2,4,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,4,9)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor18 : Polynomial := [((-310685157831/500000000000),[]),
    ((-200814842169/500000000000),[2]),
    ((310685157831/500000000000),[3,4]),
    ((-310685157831/500000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (200814842169/500000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (200814842169/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 9) (d := 4) (e := 2) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,3,4)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,4)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor19 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-62953/200000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage119Areas.bound459 S ht hs'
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
    factor17,
    factor18,
    factor19]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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

def cuts0 : List Cut := [⟨0,0,true,(87801/500000)⟩,
    ⟨1,1,true,(115403/1000000)⟩,
    ⟨2,7,false,(121631/250000)⟩,
    ⟨3,4,true,(115403/1000000)⟩,
    ⟨4,7,true,(10001/40000)⟩,
    ⟨5,9,true,(137989/1000000)⟩,
    ⟨6,6,true,(208403/1000000)⟩,
    ⟨7,2,false,(789359/1000000)⟩]

def state0 : Box := [((87801/500000),(57953/100000)),
    ((115403/1000000),(32/125)),
    ((276119/500000),(789359/1000000)),
    ((212251/500000),(289749/500000)),
    ((115403/1000000),(176841/500000)),
    ((686617/1000000),(981467/1000000)),
    ((208403/1000000),(493673/1000000)),
    ((10001/40000),(121631/250000)),
    ((819141/1000000),(1)),
    ((137989/1000000),(52987/200000)),
    ((258291/500000),(472323/500000)),
    ((594367/1000000),(34033/40000)),
    ((68923/200000),(73877/100000)),
    ((757569/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(819341/1000000)⟩,
    ⟨8,6,false,(493517/1000000)⟩,
    ⟨9,10,false,(944223/1000000)⟩,
    ⟨10,11,true,(594749/1000000)⟩,
    ⟨10,12,false,(18457/25000)⟩,
    ⟨11,5,false,(981133/1000000)⟩,
    ⟨12,11,false,(850693/1000000)⟩,
    ⟨12,12,true,(34489/100000)⟩]

def state1 : Box := [((87801/500000),(57953/100000)),
    ((115403/1000000),(32/125)),
    ((276119/500000),(789359/1000000)),
    ((212251/500000),(289749/500000)),
    ((115403/1000000),(176841/500000)),
    ((686617/1000000),(981133/1000000)),
    ((208403/1000000),(493517/1000000)),
    ((10001/40000),(121631/250000)),
    ((819341/1000000),(1)),
    ((137989/1000000),(52987/200000)),
    ((258291/500000),(944223/1000000)),
    ((594749/1000000),(850693/1000000)),
    ((34489/100000),(18457/25000)),
    ((757569/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,0,false,(289749/500000)⟩,
    ⟨14,2,true,(276213/500000)⟩,
    ⟨14,5,true,(343319/500000)⟩,
    ⟨15,3,false,(57947/100000)⟩,
    ⟨15,4,false,(88401/250000)⟩,
    ⟨16,2,false,(394673/500000)⟩,
    ⟨17,13,true,(758529/1000000)⟩,
    ⟨18,10,true,(517749/1000000)⟩]

def state2 : Box := [((87801/500000),(289749/500000)),
    ((115403/1000000),(32/125)),
    ((276213/500000),(394673/500000)),
    ((212251/500000),(57947/100000)),
    ((115403/1000000),(88401/250000)),
    ((343319/500000),(981133/1000000)),
    ((208403/1000000),(493517/1000000)),
    ((10001/40000),(121631/250000)),
    ((819341/1000000),(1)),
    ((137989/1000000),(52987/200000)),
    ((517749/1000000),(944223/1000000)),
    ((594749/1000000),(850693/1000000)),
    ((34489/100000),(18457/25000)),
    ((758529/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,3,true,(424807/1000000)⟩,
    ⟨19,9,false,(264711/1000000)⟩,
    ⟨0,0,true,(43903/250000)⟩,
    ⟨1,1,true,(115453/1000000)⟩,
    ⟨2,7,false,(486493/1000000)⟩,
    ⟨3,4,true,(115453/1000000)⟩,
    ⟨4,7,true,(62511/250000)⟩,
    ⟨5,9,true,(34501/250000)⟩]

def state3 : Box := [((43903/250000),(289749/500000)),
    ((115453/1000000),(32/125)),
    ((276213/500000),(394673/500000)),
    ((424807/1000000),(57947/100000)),
    ((115453/1000000),(88401/250000)),
    ((343319/500000),(981133/1000000)),
    ((208403/1000000),(493517/1000000)),
    ((62511/250000),(486493/1000000)),
    ((819341/1000000),(1)),
    ((34501/250000),(264711/1000000)),
    ((517749/1000000),(944223/1000000)),
    ((594749/1000000),(850693/1000000)),
    ((34489/100000),(18457/25000)),
    ((758529/1000000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(208453/1000000)⟩,
    ⟨7,2,false,(789339/1000000)⟩,
    ⟨7,8,true,(819509/1000000)⟩,
    ⟨8,6,false,(246693/500000)⟩,
    ⟨9,10,false,(188751/200000)⟩,
    ⟨10,11,true,(595419/1000000)⟩,
    ⟨10,12,false,(737559/1000000)⟩,
    ⟨11,5,false,(122521/125000)⟩]

def state4 : Box := [((43903/250000),(289749/500000)),
    ((115453/1000000),(32/125)),
    ((276213/500000),(789339/1000000)),
    ((424807/1000000),(57947/100000)),
    ((115453/1000000),(88401/250000)),
    ((343319/500000),(122521/125000)),
    ((208453/1000000),(246693/500000)),
    ((62511/250000),(486493/1000000)),
    ((819509/1000000),(1)),
    ((34501/250000),(264711/1000000)),
    ((517749/1000000),(188751/200000)),
    ((595419/1000000),(850693/1000000)),
    ((34489/100000),(737559/1000000)),
    ((758529/1000000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨12,11,false,(212627/250000)⟩,
    ⟨12,12,true,(8633/25000)⟩,
    ⟨13,0,false,(57947/100000)⟩,
    ⟨14,2,true,(55297/100000)⟩,
    ⟨14,5,true,(137331/200000)⟩,
    ⟨15,3,false,(289723/500000)⟩,
    ⟨15,4,false,(353261/1000000)⟩,
    ⟨16,2,false,(789327/1000000)⟩]

def state5 : Box := [((43903/250000),(57947/100000)),
    ((115453/1000000),(32/125)),
    ((55297/100000),(789327/1000000)),
    ((424807/1000000),(289723/500000)),
    ((115453/1000000),(353261/1000000)),
    ((137331/200000),(122521/125000)),
    ((208453/1000000),(246693/500000)),
    ((62511/250000),(486493/1000000)),
    ((819509/1000000),(1)),
    ((34501/250000),(264711/1000000)),
    ((517749/1000000),(188751/200000)),
    ((595419/1000000),(212627/250000)),
    ((8633/25000),(737559/1000000)),
    ((758529/1000000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,13,true,(7591/10000)⟩,
    ⟨18,10,true,(32377/62500)⟩,
    ⟨19,3,true,(13277/31250)⟩,
    ⟨19,9,false,(132343/500000)⟩,
    ⟨0,0,true,(8781/50000)⟩,
    ⟨1,1,true,(14449/125000)⟩,
    ⟨2,7,false,(97293/200000)⟩,
    ⟨3,4,true,(14449/125000)⟩]

def state6 : Box := [((8781/50000),(57947/100000)),
    ((14449/125000),(32/125)),
    ((55297/100000),(789327/1000000)),
    ((13277/31250),(289723/500000)),
    ((14449/125000),(353261/1000000)),
    ((137331/200000),(122521/125000)),
    ((208453/1000000),(246693/500000)),
    ((62511/250000),(97293/200000)),
    ((819509/1000000),(1)),
    ((34501/250000),(132343/500000)),
    ((32377/62500),(188751/200000)),
    ((595419/1000000),(212627/250000)),
    ((8633/25000),(737559/1000000)),
    ((7591/10000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,7,true,(12503/50000)⟩,
    ⟨5,9,true,(34509/250000)⟩,
    ⟨6,6,true,(13037/62500)⟩,
    ⟨7,2,false,(12333/15625)⟩,
    ⟨7,8,true,(819959/1000000)⟩,
    ⟨8,6,false,(246531/500000)⟩,
    ⟨9,10,false,(47147/50000)⟩,
    ⟨10,11,true,(596049/1000000)⟩]

def state7 : Box := [((8781/50000),(57947/100000)),
    ((14449/125000),(32/125)),
    ((55297/100000),(12333/15625)),
    ((13277/31250),(289723/500000)),
    ((14449/125000),(353261/1000000)),
    ((137331/200000),(122521/125000)),
    ((13037/62500),(246531/500000)),
    ((12503/50000),(97293/200000)),
    ((819959/1000000),(1)),
    ((34509/250000),(132343/500000)),
    ((32377/62500),(47147/50000)),
    ((596049/1000000),(212627/250000)),
    ((8633/25000),(737559/1000000)),
    ((7591/10000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,12,false,(368351/500000)⟩,
    ⟨11,5,false,(979399/1000000)⟩,
    ⟨12,11,false,(850269/1000000)⟩,
    ⟨12,12,true,(345817/1000000)⟩,
    ⟨13,0,false,(289723/500000)⟩,
    ⟨14,2,true,(138351/250000)⟩,
    ⟨14,5,true,(686679/1000000)⟩,
    ⟨15,3,false,(28969/50000)⟩]

def state8 : Box := [((8781/50000),(289723/500000)),
    ((14449/125000),(32/125)),
    ((138351/250000),(12333/15625)),
    ((13277/31250),(28969/50000)),
    ((14449/125000),(353261/1000000)),
    ((686679/1000000),(979399/1000000)),
    ((13037/62500),(246531/500000)),
    ((12503/50000),(97293/200000)),
    ((819959/1000000),(1)),
    ((34509/250000),(132343/500000)),
    ((32377/62500),(47147/50000)),
    ((596049/1000000),(850269/1000000)),
    ((345817/1000000),(368351/500000)),
    ((7591/10000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,4,false,(353197/1000000)⟩,
    ⟨16,2,false,(789281/1000000)⟩,
    ⟨17,13,true,(759509/1000000)⟩,
    ⟨18,10,true,(129577/250000)⟩,
    ⟨19,3,true,(424993/1000000)⟩,
    ⟨19,9,false,(264627/1000000)⟩,
    ⟨0,0,true,(175643/1000000)⟩,
    ⟨1,1,true,(57853/500000)⟩]

def state9 : Box := [((175643/1000000),(289723/500000)),
    ((57853/500000),(32/125)),
    ((138351/250000),(789281/1000000)),
    ((424993/1000000),(28969/50000)),
    ((14449/125000),(353197/1000000)),
    ((686679/1000000),(979399/1000000)),
    ((13037/62500),(246531/500000)),
    ((12503/50000),(97293/200000)),
    ((819959/1000000),(1)),
    ((34509/250000),(264627/1000000)),
    ((129577/250000),(47147/50000)),
    ((596049/1000000),(850269/1000000)),
    ((345817/1000000),(368351/500000)),
    ((759509/1000000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨2,7,false,(486433/1000000)⟩,
    ⟨3,4,true,(57853/500000)⟩,
    ⟨4,7,true,(2501/10000)⟩,
    ⟨5,9,true,(138069/1000000)⟩,
    ⟨6,6,true,(104353/500000)⟩,
    ⟨7,2,false,(157853/200000)⟩,
    ⟨7,8,true,(410173/500000)⟩,
    ⟨8,6,false,(246381/500000)⟩]

def state10 : Box := [((175643/1000000),(289723/500000)),
    ((57853/500000),(32/125)),
    ((138351/250000),(157853/200000)),
    ((424993/1000000),(28969/50000)),
    ((57853/500000),(353197/1000000)),
    ((686679/1000000),(979399/1000000)),
    ((104353/500000),(246381/500000)),
    ((2501/10000),(486433/1000000)),
    ((410173/500000),(1)),
    ((138069/1000000),(264627/1000000)),
    ((129577/250000),(47147/50000)),
    ((596049/1000000),(850269/1000000)),
    ((345817/1000000),(368351/500000)),
    ((759509/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,10,false,(471077/500000)⟩,
    ⟨10,11,true,(298367/500000)⟩,
    ⟨10,12,false,(367909/500000)⟩,
    ⟨11,5,false,(978937/1000000)⟩,
    ⟨12,11,false,(212507/250000)⟩,
    ⟨12,12,true,(346323/1000000)⟩,
    ⟨13,0,false,(28969/50000)⟩,
    ⟨14,2,true,(110733/200000)⟩]

def state11 : Box := [((175643/1000000),(28969/50000)),
    ((57853/500000),(32/125)),
    ((110733/200000),(157853/200000)),
    ((424993/1000000),(28969/50000)),
    ((57853/500000),(353197/1000000)),
    ((686679/1000000),(978937/1000000)),
    ((104353/500000),(246381/500000)),
    ((2501/10000),(486433/1000000)),
    ((410173/500000),(1)),
    ((138069/1000000),(264627/1000000)),
    ((129577/250000),(471077/500000)),
    ((298367/500000),(212507/250000)),
    ((346323/1000000),(367909/500000)),
    ((759509/1000000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨14,5,true,(686719/1000000)⟩,
    ⟨15,3,false,(289663/500000)⟩,
    ⟨15,4,false,(88263/250000)⟩,
    ⟨16,2,false,(789239/1000000)⟩,
    ⟨17,13,true,(759991/1000000)⟩,
    ⟨18,10,true,(518599/1000000)⟩,
    ⟨19,3,true,(2657/6250)⟩,
    ⟨19,9,false,(264571/1000000)⟩]

def state12 : Box := [((175643/1000000),(28969/50000)),
    ((57853/500000),(32/125)),
    ((110733/200000),(789239/1000000)),
    ((2657/6250),(289663/500000)),
    ((57853/500000),(88263/250000)),
    ((686719/1000000),(978937/1000000)),
    ((104353/500000),(246381/500000)),
    ((2501/10000),(486433/1000000)),
    ((410173/500000),(1)),
    ((138069/1000000),(264571/1000000)),
    ((518599/1000000),(471077/500000)),
    ((298367/500000),(212507/250000)),
    ((346323/1000000),(367909/500000)),
    ((759991/1000000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨0,0,true,(87831/500000)⟩,
    ⟨1,1,true,(1809/15625)⟩,
    ⟨2,7,false,(486369/1000000)⟩,
    ⟨3,4,true,(1809/15625)⟩,
    ⟨4,7,true,(250137/1000000)⟩,
    ⟨5,9,true,(34523/250000)⟩,
    ⟨6,6,true,(26097/125000)⟩,
    ⟨7,2,false,(197307/250000)⟩]

def state13 : Box := [((87831/500000),(28969/50000)),
    ((1809/15625),(32/125)),
    ((110733/200000),(197307/250000)),
    ((2657/6250),(289663/500000)),
    ((1809/15625),(88263/250000)),
    ((686719/1000000),(978937/1000000)),
    ((26097/125000),(246381/500000)),
    ((250137/1000000),(486369/1000000)),
    ((410173/500000),(1)),
    ((34523/250000),(264571/1000000)),
    ((518599/1000000),(471077/500000)),
    ((298367/500000),(212507/250000)),
    ((346323/1000000),(367909/500000)),
    ((759991/1000000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,8,true,(820587/1000000)⟩,
    ⟨8,6,false,(98513/200000)⟩,
    ⟨9,10,false,(235397/250000)⟩,
    ⟨10,11,true,(119463/200000)⟩,
    ⟨10,12,false,(147019/200000)⟩,
    ⟨11,5,false,(978369/1000000)⟩,
    ⟨12,11,false,(212459/250000)⟩,
    ⟨12,12,true,(13869/40000)⟩]

def state14 : Box := [((87831/500000),(28969/50000)),
    ((1809/15625),(32/125)),
    ((110733/200000),(197307/250000)),
    ((2657/6250),(289663/500000)),
    ((1809/15625),(88263/250000)),
    ((686719/1000000),(978369/1000000)),
    ((26097/125000),(98513/200000)),
    ((250137/1000000),(486369/1000000)),
    ((820587/1000000),(1)),
    ((34523/250000),(264571/1000000)),
    ((518599/1000000),(235397/250000)),
    ((119463/200000),(212459/250000)),
    ((13869/40000),(147019/200000)),
    ((759991/1000000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,0,false,(289663/500000)⟩,
    ⟨14,2,true,(553987/1000000)⟩,
    ⟨14,5,true,(21461/31250)⟩,
    ⟨15,3,false,(579293/1000000)⟩,
    ⟨15,4,false,(352909/1000000)⟩,
    ⟨16,2,false,(197303/250000)⟩,
    ⟨17,13,true,(760401/1000000)⟩,
    ⟨18,10,true,(518827/1000000)⟩]

def state15 : Box := [((87831/500000),(289663/500000)),
    ((1809/15625),(32/125)),
    ((553987/1000000),(197303/250000)),
    ((2657/6250),(579293/1000000)),
    ((1809/15625),(352909/1000000)),
    ((21461/31250),(978369/1000000)),
    ((26097/125000),(98513/200000)),
    ((250137/1000000),(486369/1000000)),
    ((820587/1000000),(1)),
    ((34523/250000),(264571/1000000)),
    ((518827/1000000),(235397/250000)),
    ((119463/200000),(212459/250000)),
    ((13869/40000),(147019/200000)),
    ((760401/1000000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨19,3,true,(85041/200000)⟩,
    ⟨19,9,false,(132267/500000)⟩,
    ⟨0,0,true,(175673/1000000)⟩,
    ⟨1,1,true,(115859/1000000)⟩,
    ⟨2,7,false,(6079/12500)⟩,
    ⟨3,4,true,(115859/1000000)⟩,
    ⟨4,7,true,(250161/1000000)⟩,
    ⟨5,9,true,(69057/500000)⟩]

def state16 : Box := [((175673/1000000),(289663/500000)),
    ((115859/1000000),(32/125)),
    ((553987/1000000),(197303/250000)),
    ((85041/200000),(579293/1000000)),
    ((115859/1000000),(352909/1000000)),
    ((21461/31250),(978369/1000000)),
    ((26097/125000),(98513/200000)),
    ((250161/1000000),(6079/12500)),
    ((820587/1000000),(1)),
    ((69057/500000),(132267/500000)),
    ((518827/1000000),(235397/250000)),
    ((119463/200000),(212459/250000)),
    ((13869/40000),(147019/200000)),
    ((760401/1000000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨6,6,true,(208859/1000000)⟩,
    ⟨7,2,false,(394601/500000)⟩,
    ⟨7,8,true,(164173/200000)⟩,
    ⟨8,6,false,(246177/500000)⟩,
    ⟨9,10,false,(941017/1000000)⟩,
    ⟨10,11,true,(149457/250000)⟩,
    ⟨10,12,false,(734427/1000000)⟩,
    ⟨11,5,false,(97787/100000)⟩]

def state17 : Box := [((175673/1000000),(289663/500000)),
    ((115859/1000000),(32/125)),
    ((553987/1000000),(394601/500000)),
    ((85041/200000),(579293/1000000)),
    ((115859/1000000),(352909/1000000)),
    ((21461/31250),(97787/100000)),
    ((208859/1000000),(246177/500000)),
    ((250161/1000000),(6079/12500)),
    ((164173/200000),(1)),
    ((69057/500000),(132267/500000)),
    ((518827/1000000),(941017/1000000)),
    ((149457/250000),(212459/250000)),
    ((13869/40000),(734427/1000000)),
    ((760401/1000000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,11,false,(849653/1000000)⟩,
    ⟨12,12,true,(347103/1000000)⟩,
    ⟨13,0,false,(579293/1000000)⟩,
    ⟨14,2,true,(554269/1000000)⟩,
    ⟨14,5,true,(343387/500000)⟩,
    ⟨15,3,false,(579253/1000000)⟩,
    ⟨15,4,false,(352813/1000000)⟩,
    ⟨16,2,false,(789183/1000000)⟩]

def state18 : Box := [((175673/1000000),(579293/1000000)),
    ((115859/1000000),(32/125)),
    ((554269/1000000),(789183/1000000)),
    ((85041/200000),(579253/1000000)),
    ((115859/1000000),(352813/1000000)),
    ((343387/500000),(97787/100000)),
    ((208859/1000000),(246177/500000)),
    ((250161/1000000),(6079/12500)),
    ((164173/200000),(1)),
    ((69057/500000),(132267/500000)),
    ((518827/1000000),(941017/1000000)),
    ((149457/250000),(849653/1000000)),
    ((347103/1000000),(734427/1000000)),
    ((760401/1000000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,13,true,(760753/1000000)⟩,
    ⟨18,10,true,(1622/3125)⟩,
    ⟨19,3,true,(106323/250000)⟩,
    ⟨19,9,false,(16531/62500)⟩]

def state19 : Box := [((175673/1000000),(579293/1000000)),
    ((115859/1000000),(32/125)),
    ((554269/1000000),(789183/1000000)),
    ((106323/250000),(579253/1000000)),
    ((115859/1000000),(352813/1000000)),
    ((343387/500000),(97787/100000)),
    ((208859/1000000),(246177/500000)),
    ((250161/1000000),(6079/12500)),
    ((164173/200000),(1)),
    ((69057/500000),(16531/62500)),
    ((1622/3125),(941017/1000000)),
    ((149457/250000),(849653/1000000)),
    ((347103/1000000),(734427/1000000)),
    ((760753/1000000),(1))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def final : Box := state19

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds initial phys := by
  have hs := Context34.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hc : Context34.given.all (Context34.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage119Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds final phys := by
  have hs := Context34.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage120Coordinates
