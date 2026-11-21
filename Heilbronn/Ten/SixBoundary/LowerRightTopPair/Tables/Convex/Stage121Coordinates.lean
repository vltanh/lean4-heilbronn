module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage120Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage120Areas

/-! The coordinate refinements of stage 121 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage121Coordinates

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

def initial : Box := [((175673/1000000),(579293/1000000)),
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

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage120Coordinates.final = initial := by decide +kernel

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

def factor17 : Polynomial := [((-69968130773/100000000000),[4,13]),
    ((-32331869227/100000000000),[2,13]),
    ((69968130773/100000000000),[12]),
    ((32331869227/100000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (69968130773/100000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (69968130773/100000000000)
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

def factor18 : Polynomial := [((-974807523/1562500000),[]),
    ((-623629977/1562500000),[2]),
    ((974807523/1562500000),[3,4]),
    ((-974807523/1562500000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (623629977/1562500000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (623629977/1562500000)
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
    ((-157501/500000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage120Areas.bound470 S ht hs'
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

def cuts0 : List Cut := [⟨0,0,true,(175687/1000000)⟩,
    ⟨1,1,true,(115933/1000000)⟩,
    ⟨2,7,false,(97257/200000)⟩,
    ⟨3,4,true,(115933/1000000)⟩,
    ⟨4,7,true,(250187/1000000)⟩,
    ⟨5,9,true,(27627/200000)⟩,
    ⟨6,6,true,(208933/1000000)⟩,
    ⟨7,2,false,(789173/1000000)⟩]

def state0 : Box := [((175687/1000000),(579293/1000000)),
    ((115933/1000000),(32/125)),
    ((554269/1000000),(789173/1000000)),
    ((106323/250000),(579253/1000000)),
    ((115933/1000000),(352813/1000000)),
    ((343387/500000),(97787/100000)),
    ((208933/1000000),(246177/500000)),
    ((250187/1000000),(97257/200000)),
    ((164173/200000),(1)),
    ((27627/200000),(16531/62500)),
    ((1622/3125),(941017/1000000)),
    ((149457/250000),(849653/1000000)),
    ((347103/1000000),(734427/1000000)),
    ((760753/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(410557/500000)⟩,
    ⟨8,6,false,(1538/3125)⟩,
    ⟨9,10,false,(470247/500000)⟩,
    ⟨10,11,true,(149577/250000)⟩,
    ⟨10,12,false,(733807/1000000)⟩,
    ⟨11,5,false,(977453/1000000)⟩,
    ⟨12,11,false,(212371/250000)⟩,
    ⟨12,12,true,(347453/1000000)⟩]

def state1 : Box := [((175687/1000000),(579293/1000000)),
    ((115933/1000000),(32/125)),
    ((554269/1000000),(789173/1000000)),
    ((106323/250000),(579253/1000000)),
    ((115933/1000000),(352813/1000000)),
    ((343387/500000),(977453/1000000)),
    ((208933/1000000),(1538/3125)),
    ((250187/1000000),(97257/200000)),
    ((410557/500000),(1)),
    ((27627/200000),(16531/62500)),
    ((1622/3125),(470247/500000)),
    ((149577/250000),(212371/250000)),
    ((347453/1000000),(733807/1000000)),
    ((760753/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,0,false,(579253/1000000)⟩,
    ⟨14,2,true,(277253/500000)⟩,
    ⟨14,5,true,(686799/1000000)⟩,
    ⟨15,3,false,(289609/500000)⟩,
    ⟨15,4,false,(70543/200000)⟩,
    ⟨16,2,false,(197289/250000)⟩,
    ⟨17,13,true,(30477/40000)⟩,
    ⟨18,10,true,(520457/1000000)⟩]

def state2 : Box := [((175687/1000000),(579253/1000000)),
    ((115933/1000000),(32/125)),
    ((277253/500000),(197289/250000)),
    ((106323/250000),(289609/500000)),
    ((115933/1000000),(70543/200000)),
    ((686799/1000000),(977453/1000000)),
    ((208933/1000000),(1538/3125)),
    ((250187/1000000),(97257/200000)),
    ((410557/500000),(1)),
    ((27627/200000),(16531/62500)),
    ((520457/1000000),(470247/500000)),
    ((149577/250000),(212371/250000)),
    ((347453/1000000),(733807/1000000)),
    ((30477/40000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,3,true,(425661/1000000)⟩,
    ⟨19,9,false,(264223/1000000)⟩,
    ⟨0,0,true,(175699/1000000)⟩,
    ⟨1,1,true,(23199/200000)⟩,
    ⟨2,7,false,(243123/500000)⟩,
    ⟨3,4,true,(23199/200000)⟩,
    ⟨4,7,true,(250211/1000000)⟩,
    ⟨5,9,true,(69077/500000)⟩]

def state3 : Box := [((175699/1000000),(579253/1000000)),
    ((23199/200000),(32/125)),
    ((277253/500000),(197289/250000)),
    ((425661/1000000),(289609/500000)),
    ((23199/200000),(70543/200000)),
    ((686799/1000000),(977453/1000000)),
    ((208933/1000000),(1538/3125)),
    ((250211/1000000),(243123/500000)),
    ((410557/500000),(1)),
    ((69077/500000),(264223/1000000)),
    ((520457/1000000),(470247/500000)),
    ((149577/250000),(212371/250000)),
    ((347453/1000000),(733807/1000000)),
    ((30477/40000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(41799/200000)⟩,
    ⟨7,2,false,(789147/1000000)⟩,
    ⟨7,8,true,(32853/40000)⟩,
    ⟨8,6,false,(245997/500000)⟩,
    ⟨9,10,false,(11749/12500)⟩,
    ⟨10,11,true,(599139/1000000)⟩,
    ⟨10,12,false,(732901/1000000)⟩,
    ⟨11,5,false,(15254/15625)⟩]

def state4 : Box := [((175699/1000000),(579253/1000000)),
    ((23199/200000),(32/125)),
    ((277253/500000),(789147/1000000)),
    ((425661/1000000),(289609/500000)),
    ((23199/200000),(70543/200000)),
    ((686799/1000000),(15254/15625)),
    ((41799/200000),(245997/500000)),
    ((250211/1000000),(243123/500000)),
    ((32853/40000),(1)),
    ((69077/500000),(264223/1000000)),
    ((520457/1000000),(11749/12500)),
    ((599139/1000000),(212371/250000)),
    ((347453/1000000),(732901/1000000)),
    ((30477/40000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨12,11,false,(26539/31250)⟩,
    ⟨12,12,true,(69599/200000)⟩,
    ⟨13,0,false,(289609/500000)⟩,
    ⟨14,2,true,(277593/500000)⟩,
    ⟨14,5,true,(343411/500000)⟩,
    ⟨15,3,false,(144797/250000)⟩,
    ⟨15,4,false,(352299/1000000)⟩,
    ⟨16,2,false,(197283/250000)⟩]

def state5 : Box := [((175699/1000000),(289609/500000)),
    ((23199/200000),(32/125)),
    ((277593/500000),(197283/250000)),
    ((425661/1000000),(144797/250000)),
    ((23199/200000),(352299/1000000)),
    ((343411/500000),(15254/15625)),
    ((41799/200000),(245997/500000)),
    ((250211/1000000),(243123/500000)),
    ((32853/40000),(1)),
    ((69077/500000),(264223/1000000)),
    ((520457/1000000),(11749/12500)),
    ((599139/1000000),(26539/31250)),
    ((69599/200000),(732901/1000000)),
    ((30477/40000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,13,true,(6101/8000)⟩,
    ⟨18,10,true,(65101/125000)⟩,
    ⟨19,3,true,(425731/1000000)⟩,
    ⟨19,9,false,(4128/15625)⟩,
    ⟨0,0,true,(175709/1000000)⟩,
    ⟨1,1,true,(11617/100000)⟩,
    ⟨2,7,false,(121553/250000)⟩,
    ⟨3,4,true,(11617/100000)⟩]

def state6 : Box := [((175709/1000000),(289609/500000)),
    ((11617/100000),(32/125)),
    ((277593/500000),(197283/250000)),
    ((425731/1000000),(144797/250000)),
    ((11617/100000),(352299/1000000)),
    ((343411/500000),(15254/15625)),
    ((41799/200000),(245997/500000)),
    ((250211/1000000),(121553/250000)),
    ((32853/40000),(1)),
    ((69077/500000),(4128/15625)),
    ((65101/125000),(11749/12500)),
    ((599139/1000000),(26539/31250)),
    ((69599/200000),(732901/1000000)),
    ((6101/8000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,7,true,(31279/125000)⟩,
    ⟨5,9,true,(27639/200000)⟩,
    ⟨6,6,true,(20917/100000)⟩,
    ⟨7,2,false,(789113/1000000)⟩,
    ⟨7,8,true,(12842/15625)⟩,
    ⟨8,6,false,(122897/250000)⟩,
    ⟨9,10,false,(938907/1000000)⟩,
    ⟨10,11,true,(299967/500000)⟩]

def state7 : Box := [((175709/1000000),(289609/500000)),
    ((11617/100000),(32/125)),
    ((277593/500000),(789113/1000000)),
    ((425731/1000000),(144797/250000)),
    ((11617/100000),(352299/1000000)),
    ((343411/500000),(15254/15625)),
    ((20917/100000),(122897/250000)),
    ((31279/125000),(121553/250000)),
    ((12842/15625),(1)),
    ((27639/200000),(4128/15625)),
    ((65101/125000),(938907/1000000)),
    ((299967/500000),(26539/31250)),
    ((69599/200000),(732901/1000000)),
    ((6101/8000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,12,false,(731813/1000000)⟩,
    ⟨11,5,false,(975303/1000000)⟩,
    ⟨12,11,false,(848939/1000000)⟩,
    ⟨12,12,true,(348631/1000000)⟩,
    ⟨13,0,false,(144797/250000)⟩,
    ⟨14,2,true,(34733/62500)⟩,
    ⟨14,5,true,(171713/250000)⟩,
    ⟨15,3,false,(115821/200000)⟩]

def state8 : Box := [((175709/1000000),(144797/250000)),
    ((11617/100000),(32/125)),
    ((34733/62500),(789113/1000000)),
    ((425731/1000000),(115821/200000)),
    ((11617/100000),(352299/1000000)),
    ((171713/250000),(975303/1000000)),
    ((20917/100000),(122897/250000)),
    ((31279/125000),(121553/250000)),
    ((12842/15625),(1)),
    ((27639/200000),(4128/15625)),
    ((65101/125000),(938907/1000000)),
    ((299967/500000),(848939/1000000)),
    ((348631/1000000),(731813/1000000)),
    ((6101/8000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,4,false,(17611/50000)⟩,
    ⟨16,2,false,(789073/1000000)⟩,
    ⟨17,13,true,(763139/1000000)⟩,
    ⟨18,10,true,(13029/25000)⟩,
    ⟨19,3,true,(425893/1000000)⟩,
    ⟨19,9,false,(132059/500000)⟩,
    ⟨0,0,true,(87869/500000)⟩,
    ⟨1,1,true,(116313/1000000)⟩]

def state9 : Box := [((87869/500000),(144797/250000)),
    ((116313/1000000),(32/125)),
    ((34733/62500),(789073/1000000)),
    ((425893/1000000),(115821/200000)),
    ((11617/100000),(17611/50000)),
    ((171713/250000),(975303/1000000)),
    ((20917/100000),(122897/250000)),
    ((31279/125000),(121553/250000)),
    ((12842/15625),(1)),
    ((27639/200000),(132059/500000)),
    ((13029/25000),(938907/1000000)),
    ((299967/500000),(848939/1000000)),
    ((348631/1000000),(731813/1000000)),
    ((763139/1000000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨2,7,false,(486171/1000000)⟩,
    ⟨3,4,true,(116313/1000000)⟩,
    ⟨4,7,true,(125141/500000)⟩,
    ⟨5,9,true,(34559/250000)⟩,
    ⟨6,6,true,(209313/1000000)⟩,
    ⟨7,2,false,(789053/1000000)⟩,
    ⟨7,8,true,(822371/1000000)⟩,
    ⟨8,6,false,(122803/250000)⟩]

def state10 : Box := [((87869/500000),(144797/250000)),
    ((116313/1000000),(32/125)),
    ((34733/62500),(789053/1000000)),
    ((425893/1000000),(115821/200000)),
    ((116313/1000000),(17611/50000)),
    ((171713/250000),(975303/1000000)),
    ((209313/1000000),(122803/250000)),
    ((125141/500000),(486171/1000000)),
    ((822371/1000000),(1)),
    ((34559/250000),(132059/500000)),
    ((13029/25000),(938907/1000000)),
    ((299967/500000),(848939/1000000)),
    ((348631/1000000),(731813/1000000)),
    ((763139/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,10,false,(937931/1000000)⟩,
    ⟨10,11,true,(120161/200000)⟩,
    ⟨10,12,false,(365343/500000)⟩,
    ⟨11,5,false,(974707/1000000)⟩,
    ⟨12,11,false,(848627/1000000)⟩,
    ⟨12,12,true,(349281/1000000)⟩,
    ⟨13,0,false,(115821/200000)⟩,
    ⟨14,2,true,(139017/250000)⟩]

def state11 : Box := [((87869/500000),(115821/200000)),
    ((116313/1000000),(32/125)),
    ((139017/250000),(789053/1000000)),
    ((425893/1000000),(115821/200000)),
    ((116313/1000000),(17611/50000)),
    ((171713/250000),(974707/1000000)),
    ((209313/1000000),(122803/250000)),
    ((125141/500000),(486171/1000000)),
    ((822371/1000000),(1)),
    ((34559/250000),(132059/500000)),
    ((13029/25000),(937931/1000000)),
    ((120161/200000),(848627/1000000)),
    ((349281/1000000),(365343/500000)),
    ((763139/1000000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨14,5,true,(85863/125000)⟩,
    ⟨15,3,false,(579037/1000000)⟩,
    ⟨15,4,false,(176019/500000)⟩,
    ⟨16,2,false,(789021/1000000)⟩,
    ⟨17,13,true,(763747/1000000)⟩,
    ⟨18,10,true,(521531/1000000)⟩,
    ⟨19,3,true,(426051/1000000)⟩,
    ⟨19,9,false,(16503/62500)⟩]

def state12 : Box := [((87869/500000),(115821/200000)),
    ((116313/1000000),(32/125)),
    ((139017/250000),(789021/1000000)),
    ((426051/1000000),(579037/1000000)),
    ((116313/1000000),(176019/500000)),
    ((85863/125000),(974707/1000000)),
    ((209313/1000000),(122803/250000)),
    ((125141/500000),(486171/1000000)),
    ((822371/1000000),(1)),
    ((34559/250000),(16503/62500)),
    ((521531/1000000),(937931/1000000)),
    ((120161/200000),(848627/1000000)),
    ((349281/1000000),(365343/500000)),
    ((763747/1000000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨0,0,true,(175761/1000000)⟩,
    ⟨1,1,true,(116403/1000000)⟩,
    ⟨2,7,false,(486091/1000000)⟩,
    ⟨3,4,true,(116403/1000000)⟩,
    ⟨4,7,true,(31291/125000)⟩,
    ⟨5,9,true,(27653/200000)⟩,
    ⟨6,6,true,(209403/1000000)⟩,
    ⟨7,2,false,(789007/1000000)⟩]

def state13 : Box := [((175761/1000000),(115821/200000)),
    ((116403/1000000),(32/125)),
    ((139017/250000),(789007/1000000)),
    ((426051/1000000),(579037/1000000)),
    ((116403/1000000),(176019/500000)),
    ((85863/125000),(974707/1000000)),
    ((209403/1000000),(122803/250000)),
    ((31291/125000),(486091/1000000)),
    ((822371/1000000),(1)),
    ((27653/200000),(16503/62500)),
    ((521531/1000000),(937931/1000000)),
    ((120161/200000),(848627/1000000)),
    ((349281/1000000),(365343/500000)),
    ((763747/1000000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,8,true,(822683/1000000)⟩,
    ⟨8,6,false,(245479/500000)⟩,
    ⟨9,10,false,(93721/100000)⟩,
    ⟨10,11,true,(120311/200000)⟩,
    ⟨10,12,false,(45609/62500)⟩,
    ⟨11,5,false,(38959/40000)⟩,
    ⟨12,11,false,(212093/250000)⟩,
    ⟨12,12,true,(34981/100000)⟩]

def state14 : Box := [((175761/1000000),(115821/200000)),
    ((116403/1000000),(32/125)),
    ((139017/250000),(789007/1000000)),
    ((426051/1000000),(579037/1000000)),
    ((116403/1000000),(176019/500000)),
    ((85863/125000),(38959/40000)),
    ((209403/1000000),(245479/500000)),
    ((31291/125000),(486091/1000000)),
    ((822683/1000000),(1)),
    ((27653/200000),(16503/62500)),
    ((521531/1000000),(93721/100000)),
    ((120311/200000),(212093/250000)),
    ((34981/100000),(45609/62500)),
    ((763747/1000000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,0,false,(579037/1000000)⟩,
    ⟨14,2,true,(278243/500000)⟩,
    ⟨14,5,true,(21467/31250)⟩,
    ⟨15,3,false,(289497/500000)⟩,
    ⟨15,4,false,(351859/1000000)⟩,
    ⟨16,2,false,(394493/500000)⟩,
    ⟨17,13,true,(764271/1000000)⟩,
    ⟨18,10,true,(521827/1000000)⟩]

def state15 : Box := [((175761/1000000),(579037/1000000)),
    ((116403/1000000),(32/125)),
    ((278243/500000),(394493/500000)),
    ((426051/1000000),(289497/500000)),
    ((116403/1000000),(351859/1000000)),
    ((21467/31250),(38959/40000)),
    ((209403/1000000),(245479/500000)),
    ((31291/125000),(486091/1000000)),
    ((822683/1000000),(1)),
    ((27653/200000),(16503/62500)),
    ((521827/1000000),(93721/100000)),
    ((120311/200000),(212093/250000)),
    ((34981/100000),(45609/62500)),
    ((764271/1000000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨19,3,true,(426159/1000000)⟩,
    ⟨19,9,false,(33/125)⟩,
    ⟨0,0,true,(5493/31250)⟩,
    ⟨1,1,true,(3641/31250)⟩,
    ⟨2,7,false,(121507/250000)⟩,
    ⟨3,4,true,(3641/31250)⟩,
    ⟨4,7,true,(250359/1000000)⟩,
    ⟨5,9,true,(27659/200000)⟩]

def state16 : Box := [((5493/31250),(579037/1000000)),
    ((3641/31250),(32/125)),
    ((278243/500000),(394493/500000)),
    ((426159/1000000),(289497/500000)),
    ((3641/31250),(351859/1000000)),
    ((21467/31250),(38959/40000)),
    ((209403/1000000),(245479/500000)),
    ((250359/1000000),(121507/250000)),
    ((822683/1000000),(1)),
    ((27659/200000),(33/125)),
    ((521827/1000000),(93721/100000)),
    ((120311/200000),(212093/250000)),
    ((34981/100000),(45609/62500)),
    ((764271/1000000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨6,6,true,(26189/125000)⟩,
    ⟨7,2,false,(197243/250000)⟩,
    ⟨7,8,true,(205761/250000)⟩,
    ⟨8,6,false,(490683/1000000)⟩,
    ⟨9,10,false,(468237/500000)⟩,
    ⟨10,11,true,(150557/250000)⟩,
    ⟨10,12,false,(36443/50000)⟩,
    ⟨11,5,false,(38933/40000)⟩]

def state17 : Box := [((5493/31250),(579037/1000000)),
    ((3641/31250),(32/125)),
    ((278243/500000),(197243/250000)),
    ((426159/1000000),(289497/500000)),
    ((3641/31250),(351859/1000000)),
    ((21467/31250),(38933/40000)),
    ((26189/125000),(490683/1000000)),
    ((250359/1000000),(121507/250000)),
    ((205761/250000),(1)),
    ((27659/200000),(33/125)),
    ((521827/1000000),(468237/500000)),
    ((150557/250000),(212093/250000)),
    ((34981/100000),(36443/50000)),
    ((764271/1000000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,11,false,(424063/500000)⟩,
    ⟨12,12,true,(175157/500000)⟩,
    ⟨13,0,false,(289497/500000)⟩,
    ⟨14,2,true,(278429/500000)⟩,
    ⟨14,5,true,(343487/500000)⟩,
    ⟨15,3,false,(289471/500000)⟩,
    ⟨15,4,false,(351737/1000000)⟩,
    ⟨16,2,false,(788947/1000000)⟩]

def state18 : Box := [((5493/31250),(289497/500000)),
    ((3641/31250),(32/125)),
    ((278429/500000),(788947/1000000)),
    ((426159/1000000),(289471/500000)),
    ((3641/31250),(351737/1000000)),
    ((343487/500000),(38933/40000)),
    ((26189/125000),(490683/1000000)),
    ((250359/1000000),(121507/250000)),
    ((205761/250000),(1)),
    ((27659/200000),(33/125)),
    ((521827/1000000),(468237/500000)),
    ((150557/250000),(424063/500000)),
    ((175157/500000),(36443/50000)),
    ((764271/1000000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,13,true,(764729/1000000)⟩,
    ⟨18,10,true,(522109/1000000)⟩,
    ⟨19,3,true,(426271/1000000)⟩,
    ⟨19,9,false,(5279/20000)⟩]

def state19 : Box := [((5493/31250),(289497/500000)),
    ((3641/31250),(32/125)),
    ((278429/500000),(788947/1000000)),
    ((426271/1000000),(289471/500000)),
    ((3641/31250),(351737/1000000)),
    ((343487/500000),(38933/40000)),
    ((26189/125000),(490683/1000000)),
    ((250359/1000000),(121507/250000)),
    ((205761/250000),(1)),
    ((27659/200000),(5279/20000)),
    ((522109/1000000),(468237/500000)),
    ((150557/250000),(424063/500000)),
    ((175157/500000),(36443/50000)),
    ((764729/1000000),(1))]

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
  have hstart := intersectBoxes_sound hstart (Stage120Coordinates.final_holds S ht hs')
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage121Coordinates
