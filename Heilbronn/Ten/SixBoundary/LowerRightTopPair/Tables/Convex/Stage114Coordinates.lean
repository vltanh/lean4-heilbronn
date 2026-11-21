module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage113Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage113Areas

/-! The coordinate refinements of stage 114 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage114Coordinates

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

def initial : Box := [((175279/1000000),(580439/1000000)),
    ((56699/500000),(32/125)),
    ((108927/200000),(790061/1000000)),
    ((210697/500000),(580421/1000000)),
    ((56699/500000),(1116/3125)),
    ((34301/50000),(31099/31250)),
    ((103199/500000),(498687/1000000)),
    ((124699/500000),(487451/1000000)),
    ((162517/200000),(1)),
    ((34359/250000),(266659/1000000)),
    ((101363/200000),(958741/1000000)),
    ((581379/1000000),(855003/1000000)),
    ((67111/200000),(75479/100000)),
    ((14903/20000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage113Coordinates.final = initial := by decide +kernel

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

def factor17 : Polynomial := [((-705664010777/1000000000000),[4,13]),
    ((-317335989223/1000000000000),[2,13]),
    ((705664010777/1000000000000),[12]),
    ((317335989223/1000000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (705664010777/1000000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (705664010777/1000000000000)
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

def factor18 : Polynomial := [((-122342007337/200000000000),[]),
    ((-82257992663/200000000000),[2]),
    ((122342007337/200000000000),[3,4]),
    ((-122342007337/200000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (82257992663/200000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (82257992663/200000000000)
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
    ((-7847/25000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage113Areas.bound445 S ht hs'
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

def cuts0 : List Cut := [⟨0,0,true,(35057/200000)⟩,
    ⟨1,1,true,(11343/100000)⟩,
    ⟨2,7,false,(121859/250000)⟩,
    ⟨3,4,true,(11343/100000)⟩,
    ⟨4,7,true,(24941/100000)⟩,
    ⟨5,9,true,(27489/200000)⟩,
    ⟨6,6,true,(20643/100000)⟩,
    ⟨7,2,false,(790057/1000000)⟩]

def state0 : Box := [((35057/200000),(580439/1000000)),
    ((11343/100000),(32/125)),
    ((108927/200000),(790057/1000000)),
    ((210697/500000),(580421/1000000)),
    ((11343/100000),(1116/3125)),
    ((34301/50000),(31099/31250)),
    ((20643/100000),(498687/1000000)),
    ((24941/100000),(121859/250000)),
    ((162517/200000),(1)),
    ((27489/200000),(266659/1000000)),
    ((101363/200000),(958741/1000000)),
    ((581379/1000000),(855003/1000000)),
    ((67111/200000),(75479/100000)),
    ((14903/20000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(406347/500000)⟩,
    ⟨8,6,false,(498601/1000000)⟩,
    ⟨9,10,false,(479253/500000)⟩,
    ⟨10,11,true,(290789/500000)⟩,
    ⟨10,12,false,(37727/50000)⟩,
    ⟨11,5,false,(497499/500000)⟩,
    ⟨12,11,false,(42747/50000)⟩,
    ⟨12,12,true,(335693/1000000)⟩]

def state1 : Box := [((35057/200000),(580439/1000000)),
    ((11343/100000),(32/125)),
    ((108927/200000),(790057/1000000)),
    ((210697/500000),(580421/1000000)),
    ((11343/100000),(1116/3125)),
    ((34301/50000),(497499/500000)),
    ((20643/100000),(498601/1000000)),
    ((24941/100000),(121859/250000)),
    ((406347/500000),(1)),
    ((27489/200000),(266659/1000000)),
    ((101363/200000),(479253/500000)),
    ((290789/500000),(42747/50000)),
    ((335693/1000000),(37727/50000)),
    ((14903/20000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,0,false,(580421/1000000)⟩,
    ⟨14,2,true,(68091/125000)⟩,
    ⟨14,5,true,(686031/1000000)⟩,
    ⟨15,3,false,(290203/500000)⟩,
    ⟨15,4,false,(89269/250000)⟩,
    ⟨16,2,false,(15801/20000)⟩,
    ⟨17,13,true,(93213/125000)⟩,
    ⟨18,10,true,(507613/1000000)⟩]

def state2 : Box := [((35057/200000),(580421/1000000)),
    ((11343/100000),(32/125)),
    ((68091/125000),(15801/20000)),
    ((210697/500000),(290203/500000)),
    ((11343/100000),(89269/250000)),
    ((686031/1000000),(497499/500000)),
    ((20643/100000),(498601/1000000)),
    ((24941/100000),(121859/250000)),
    ((406347/500000),(1)),
    ((27489/200000),(266659/1000000)),
    ((507613/1000000),(479253/500000)),
    ((290789/500000),(42747/50000)),
    ((335693/1000000),(37727/50000)),
    ((93213/125000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,3,true,(421571/1000000)⟩,
    ⟨19,9,false,(266529/1000000)⟩,
    ⟨0,0,true,(17529/100000)⟩,
    ⟨1,1,true,(22691/200000)⟩,
    ⟨2,7,false,(243709/500000)⟩,
    ⟨3,4,true,(22691/200000)⟩,
    ⟨4,7,true,(12471/50000)⟩,
    ⟨5,9,true,(34363/250000)⟩]

def state3 : Box := [((17529/100000),(580421/1000000)),
    ((22691/200000),(32/125)),
    ((68091/125000),(15801/20000)),
    ((421571/1000000),(290203/500000)),
    ((22691/200000),(89269/250000)),
    ((686031/1000000),(497499/500000)),
    ((20643/100000),(498601/1000000)),
    ((12471/50000),(243709/500000)),
    ((406347/500000),(1)),
    ((34363/250000),(266529/1000000)),
    ((507613/1000000),(479253/500000)),
    ((290789/500000),(42747/50000)),
    ((335693/1000000),(37727/50000)),
    ((93213/125000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(41291/200000)⟩,
    ⟨7,2,false,(395023/500000)⟩,
    ⟨7,8,true,(406389/500000)⟩,
    ⟨8,6,false,(99707/200000)⟩,
    ⟨9,10,false,(239561/250000)⟩,
    ⟨10,11,true,(29097/50000)⟩,
    ⟨10,12,false,(188543/250000)⟩,
    ⟨11,5,false,(248617/250000)⟩]

def state4 : Box := [((17529/100000),(580421/1000000)),
    ((22691/200000),(32/125)),
    ((68091/125000),(395023/500000)),
    ((421571/1000000),(290203/500000)),
    ((22691/200000),(89269/250000)),
    ((686031/1000000),(248617/250000)),
    ((41291/200000),(99707/200000)),
    ((12471/50000),(243709/500000)),
    ((406389/500000),(1)),
    ((34363/250000),(266529/1000000)),
    ((507613/1000000),(239561/250000)),
    ((29097/50000),(42747/50000)),
    ((335693/1000000),(188543/250000)),
    ((93213/125000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨12,11,false,(854851/1000000)⟩,
    ⟨12,12,true,(335911/1000000)⟩,
    ⟨13,0,false,(290203/500000)⟩,
    ⟨14,2,true,(545019/1000000)⟩,
    ⟨14,5,true,(686041/1000000)⟩,
    ⟨15,3,false,(290197/500000)⟩,
    ⟨15,4,false,(356879/1000000)⟩,
    ⟨16,2,false,(790041/1000000)⟩]

def state5 : Box := [((17529/100000),(290203/500000)),
    ((22691/200000),(32/125)),
    ((545019/1000000),(790041/1000000)),
    ((421571/1000000),(290197/500000)),
    ((22691/200000),(356879/1000000)),
    ((686041/1000000),(248617/250000)),
    ((41291/200000),(99707/200000)),
    ((12471/50000),(243709/500000)),
    ((406389/500000),(1)),
    ((34363/250000),(266529/1000000)),
    ((507613/1000000),(239561/250000)),
    ((29097/50000),(854851/1000000)),
    ((335911/1000000),(188543/250000)),
    ((93213/125000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,13,true,(373011/500000)⟩,
    ⟨18,10,true,(507761/1000000)⟩,
    ⟨19,3,true,(527/1250)⟩,
    ⟨19,9,false,(266517/1000000)⟩,
    ⟨0,0,true,(87647/500000)⟩,
    ⟨1,1,true,(14191/125000)⟩,
    ⟨2,7,false,(121851/250000)⟩,
    ⟨3,4,true,(14191/125000)⟩]

def state6 : Box := [((87647/500000),(290203/500000)),
    ((14191/125000),(32/125)),
    ((545019/1000000),(790041/1000000)),
    ((527/1250),(290197/500000)),
    ((14191/125000),(356879/1000000)),
    ((686041/1000000),(248617/250000)),
    ((41291/200000),(99707/200000)),
    ((12471/50000),(121851/250000)),
    ((406389/500000),(1)),
    ((34363/250000),(266517/1000000)),
    ((507761/1000000),(239561/250000)),
    ((29097/50000),(854851/1000000)),
    ((335911/1000000),(188543/250000)),
    ((373011/500000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,7,true,(62357/250000)⟩,
    ⟨5,9,true,(137469/1000000)⟩,
    ⟨6,6,true,(3227/15625)⟩,
    ⟨7,2,false,(790033/1000000)⟩,
    ⟨7,8,true,(813019/1000000)⟩,
    ⟨8,6,false,(124591/250000)⟩,
    ⟨9,10,false,(957801/1000000)⟩,
    ⟨10,11,true,(36391/62500)⟩]

def state7 : Box := [((87647/500000),(290203/500000)),
    ((14191/125000),(32/125)),
    ((545019/1000000),(790033/1000000)),
    ((527/1250),(290197/500000)),
    ((14191/125000),(356879/1000000)),
    ((686041/1000000),(248617/250000)),
    ((3227/15625),(124591/250000)),
    ((62357/250000),(121851/250000)),
    ((813019/1000000),(1)),
    ((137469/1000000),(266517/1000000)),
    ((507761/1000000),(957801/1000000)),
    ((36391/62500),(854851/1000000)),
    ((335911/1000000),(188543/250000)),
    ((373011/500000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,12,false,(150749/200000)⟩,
    ⟨11,5,false,(248513/250000)⟩,
    ⟨12,11,false,(854737/1000000)⟩,
    ⟨12,12,true,(42019/125000)⟩,
    ⟨13,0,false,(290197/500000)⟩,
    ⟨14,2,true,(545247/1000000)⟩,
    ⟨14,5,true,(171513/250000)⟩,
    ⟨15,3,false,(580359/1000000)⟩]

def state8 : Box := [((87647/500000),(290197/500000)),
    ((14191/125000),(32/125)),
    ((545247/1000000),(790033/1000000)),
    ((527/1250),(580359/1000000)),
    ((14191/125000),(356879/1000000)),
    ((171513/250000),(248513/250000)),
    ((3227/15625),(124591/250000)),
    ((62357/250000),(121851/250000)),
    ((813019/1000000),(1)),
    ((137469/1000000),(266517/1000000)),
    ((507761/1000000),(957801/1000000)),
    ((36391/62500),(854737/1000000)),
    ((42019/125000),(150749/200000)),
    ((373011/500000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,4,false,(356847/1000000)⟩,
    ⟨16,2,false,(12344/15625)⟩,
    ⟨17,13,true,(93279/125000)⟩,
    ⟨18,10,true,(507899/1000000)⟩,
    ⟨19,3,true,(42167/100000)⟩,
    ⟨19,9,false,(133243/500000)⟩,
    ⟨0,0,true,(87653/500000)⟩,
    ⟨1,1,true,(28397/250000)⟩]

def state9 : Box := [((87653/500000),(290197/500000)),
    ((28397/250000),(32/125)),
    ((545247/1000000),(12344/15625)),
    ((42167/100000),(580359/1000000)),
    ((14191/125000),(356847/1000000)),
    ((171513/250000),(248513/250000)),
    ((3227/15625),(124591/250000)),
    ((62357/250000),(121851/250000)),
    ((813019/1000000),(1)),
    ((137469/1000000),(133243/500000)),
    ((507899/1000000),(957801/1000000)),
    ((36391/62500),(854737/1000000)),
    ((42019/125000),(150749/200000)),
    ((93279/125000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨2,7,false,(487387/1000000)⟩,
    ⟨3,4,true,(28397/250000)⟩,
    ⟨4,7,true,(249449/1000000)⟩,
    ⟨5,9,true,(68743/500000)⟩,
    ⟨6,6,true,(51647/250000)⟩,
    ⟨7,2,false,(98751/125000)⟩,
    ⟨7,8,true,(406611/500000)⟩,
    ⟨8,6,false,(249103/500000)⟩]

def state10 : Box := [((87653/500000),(290197/500000)),
    ((28397/250000),(32/125)),
    ((545247/1000000),(98751/125000)),
    ((42167/100000),(580359/1000000)),
    ((28397/250000),(356847/1000000)),
    ((171513/250000),(248513/250000)),
    ((51647/250000),(249103/500000)),
    ((249449/1000000),(487387/1000000)),
    ((406611/500000),(1)),
    ((68743/500000),(133243/500000)),
    ((507899/1000000),(957801/1000000)),
    ((36391/62500),(854737/1000000)),
    ((42019/125000),(150749/200000)),
    ((93279/125000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,10,false,(478689/500000)⟩,
    ⟨10,11,true,(2913/5000)⟩,
    ⟨10,12,false,(75331/100000)⟩,
    ⟨11,5,false,(993837/1000000)⟩,
    ⟨12,11,false,(6837/8000)⟩,
    ⟨12,12,true,(67279/200000)⟩,
    ⟨13,0,false,(580359/1000000)⟩,
    ⟨14,2,true,(109073/200000)⟩]

def state11 : Box := [((87653/500000),(580359/1000000)),
    ((28397/250000),(32/125)),
    ((109073/200000),(98751/125000)),
    ((42167/100000),(580359/1000000)),
    ((28397/250000),(356847/1000000)),
    ((171513/250000),(993837/1000000)),
    ((51647/250000),(249103/500000)),
    ((249449/1000000),(487387/1000000)),
    ((406611/500000),(1)),
    ((68743/500000),(133243/500000)),
    ((507899/1000000),(478689/500000)),
    ((2913/5000),(6837/8000)),
    ((67279/200000),(75331/100000)),
    ((93279/125000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨14,5,true,(343037/500000)⟩,
    ⟨15,3,false,(580331/1000000)⟩,
    ⟨15,4,false,(356769/1000000)⟩,
    ⟨16,2,false,(157999/200000)⟩,
    ⟨17,13,true,(746481/1000000)⟩,
    ⟨18,10,true,(127011/250000)⟩,
    ⟨19,3,true,(421739/1000000)⟩,
    ⟨19,9,false,(266457/1000000)⟩]

def state12 : Box := [((87653/500000),(580359/1000000)),
    ((28397/250000),(32/125)),
    ((109073/200000),(157999/200000)),
    ((421739/1000000),(580331/1000000)),
    ((28397/250000),(356769/1000000)),
    ((343037/500000),(993837/1000000)),
    ((51647/250000),(249103/500000)),
    ((249449/1000000),(487387/1000000)),
    ((406611/500000),(1)),
    ((68743/500000),(266457/1000000)),
    ((127011/250000),(478689/500000)),
    ((2913/5000),(6837/8000)),
    ((67279/200000),(75331/100000)),
    ((746481/1000000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨0,0,true,(43829/250000)⟩,
    ⟨1,1,true,(113619/1000000)⟩,
    ⟨2,7,false,(243677/500000)⟩,
    ⟨3,4,true,(113619/1000000)⟩,
    ⟨4,7,true,(62367/250000)⟩,
    ⟨5,9,true,(137497/1000000)⟩,
    ⟨6,6,true,(206619/1000000)⟩,
    ⟨7,2,false,(78999/100000)⟩]

def state13 : Box := [((43829/250000),(580359/1000000)),
    ((113619/1000000),(32/125)),
    ((109073/200000),(78999/100000)),
    ((421739/1000000),(580331/1000000)),
    ((113619/1000000),(356769/1000000)),
    ((343037/500000),(993837/1000000)),
    ((206619/1000000),(249103/500000)),
    ((62367/250000),(243677/500000)),
    ((406611/500000),(1)),
    ((137497/1000000),(266457/1000000)),
    ((127011/250000),(478689/500000)),
    ((2913/5000),(6837/8000)),
    ((67279/200000),(75331/100000)),
    ((746481/1000000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,8,true,(406667/500000)⟩,
    ⟨8,6,false,(249057/500000)⟩,
    ⟨9,10,false,(957097/1000000)⟩,
    ⟨10,11,true,(582877/1000000)⟩,
    ⟨10,12,false,(376489/500000)⟩,
    ⟨11,5,false,(993559/1000000)⟩,
    ⟨12,11,false,(427271/500000)⟩,
    ⟨12,12,true,(168287/500000)⟩]

def state14 : Box := [((43829/250000),(580359/1000000)),
    ((113619/1000000),(32/125)),
    ((109073/200000),(78999/100000)),
    ((421739/1000000),(580331/1000000)),
    ((113619/1000000),(356769/1000000)),
    ((343037/500000),(993559/1000000)),
    ((206619/1000000),(249057/500000)),
    ((62367/250000),(243677/500000)),
    ((406667/500000),(1)),
    ((137497/1000000),(266457/1000000)),
    ((127011/250000),(957097/1000000)),
    ((582877/1000000),(427271/500000)),
    ((168287/500000),(376489/500000)),
    ((746481/1000000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,0,false,(580331/1000000)⟩,
    ⟨14,2,true,(545517/1000000)⟩,
    ⟨14,5,true,(686089/1000000)⟩,
    ⟨15,3,false,(145079/250000)⟩,
    ⟨15,4,false,(89173/250000)⟩,
    ⟨16,2,false,(394991/500000)⟩,
    ⟨17,13,true,(186671/250000)⟩,
    ⟨18,10,true,(508149/1000000)⟩]

def state15 : Box := [((43829/250000),(580331/1000000)),
    ((113619/1000000),(32/125)),
    ((545517/1000000),(394991/500000)),
    ((421739/1000000),(145079/250000)),
    ((113619/1000000),(89173/250000)),
    ((686089/1000000),(993559/1000000)),
    ((206619/1000000),(249057/500000)),
    ((62367/250000),(243677/500000)),
    ((406667/500000),(1)),
    ((137497/1000000),(266457/1000000)),
    ((508149/1000000),(957097/1000000)),
    ((582877/1000000),(427271/500000)),
    ((168287/500000),(376489/500000)),
    ((186671/250000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨19,3,true,(421781/1000000)⟩,
    ⟨19,9,false,(266439/1000000)⟩,
    ⟨0,0,true,(175321/1000000)⟩,
    ⟨1,1,true,(56829/500000)⟩,
    ⟨2,7,false,(15229/31250)⟩,
    ⟨3,4,true,(56829/500000)⟩,
    ⟨4,7,true,(6237/25000)⟩,
    ⟨5,9,true,(34377/250000)⟩]

def state16 : Box := [((175321/1000000),(580331/1000000)),
    ((56829/500000),(32/125)),
    ((545517/1000000),(394991/500000)),
    ((421781/1000000),(145079/250000)),
    ((56829/500000),(89173/250000)),
    ((686089/1000000),(993559/1000000)),
    ((206619/1000000),(249057/500000)),
    ((6237/25000),(15229/31250)),
    ((406667/500000),(1)),
    ((34377/250000),(266439/1000000)),
    ((508149/1000000),(957097/1000000)),
    ((582877/1000000),(427271/500000)),
    ((168287/500000),(376489/500000)),
    ((186671/250000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨6,6,true,(103329/500000)⟩,
    ⟨7,2,false,(789977/1000000)⟩,
    ⟨7,8,true,(162693/200000)⟩,
    ⟨8,6,false,(498013/1000000)⟩,
    ⟨9,10,false,(47841/50000)⟩,
    ⟨10,11,true,(583109/1000000)⟩,
    ⟨10,12,false,(752683/1000000)⟩,
    ⟨11,5,false,(993323/1000000)⟩]

def state17 : Box := [((175321/1000000),(580331/1000000)),
    ((56829/500000),(32/125)),
    ((545517/1000000),(789977/1000000)),
    ((421781/1000000),(145079/250000)),
    ((56829/500000),(89173/250000)),
    ((686089/1000000),(993323/1000000)),
    ((103329/500000),(498013/1000000)),
    ((6237/25000),(15229/31250)),
    ((162693/200000),(1)),
    ((34377/250000),(266439/1000000)),
    ((508149/1000000),(47841/50000)),
    ((583109/1000000),(427271/500000)),
    ((168287/500000),(752683/1000000)),
    ((186671/250000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,11,false,(427233/500000)⟩,
    ⟨12,12,true,(336737/1000000)⟩,
    ⟨13,0,false,(145079/250000)⟩,
    ⟨14,2,true,(545647/1000000)⟩,
    ⟨14,5,true,(6861/10000)⟩,
    ⟨15,3,false,(290149/500000)⟩,
    ⟨15,4,false,(178323/500000)⟩,
    ⟨16,2,false,(789969/1000000)⟩]

def state18 : Box := [((175321/1000000),(145079/250000)),
    ((56829/500000),(32/125)),
    ((545647/1000000),(789969/1000000)),
    ((421781/1000000),(290149/500000)),
    ((56829/500000),(178323/500000)),
    ((6861/10000),(993323/1000000)),
    ((103329/500000),(498013/1000000)),
    ((6237/25000),(15229/31250)),
    ((162693/200000),(1)),
    ((34377/250000),(266439/1000000)),
    ((508149/1000000),(47841/50000)),
    ((583109/1000000),(427233/500000)),
    ((336737/1000000),(752683/1000000)),
    ((186671/250000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,13,true,(746847/1000000)⟩,
    ⟨18,10,true,(127061/250000)⟩,
    ⟨19,3,true,(421823/1000000)⟩,
    ⟨19,9,false,(133211/500000)⟩]

def state19 : Box := [((175321/1000000),(145079/250000)),
    ((56829/500000),(32/125)),
    ((545647/1000000),(789969/1000000)),
    ((421823/1000000),(290149/500000)),
    ((56829/500000),(178323/500000)),
    ((6861/10000),(993323/1000000)),
    ((103329/500000),(498013/1000000)),
    ((6237/25000),(15229/31250)),
    ((162693/200000),(1)),
    ((34377/250000),(133211/500000)),
    ((127061/250000),(47841/50000)),
    ((583109/1000000),(427233/500000)),
    ((336737/1000000),(752683/1000000)),
    ((746847/1000000),(1))]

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
  have hstart := intersectBoxes_sound hstart (Stage113Coordinates.final_holds S ht hs')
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage114Coordinates
