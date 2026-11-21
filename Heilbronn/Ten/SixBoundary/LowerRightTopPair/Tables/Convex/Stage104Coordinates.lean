module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context33
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage103Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage103Areas

/-! The coordinate refinements of stage 104 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage104Coordinates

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

def initial : Box := [((43823/250000),(576279/1000000)),
    ((113923/1000000),(32/125)),
    ((36261/62500),(197473/250000)),
    ((84079/200000),(145043/250000)),
    ((113923/1000000),(44883/125000)),
    ((686081/1000000),(989/1000)),
    ((340479/1000000),(248767/500000)),
    ((24939/100000),(446529/1000000)),
    ((418547/500000),(1)),
    ((17193/125000),(135963/500000)),
    ((257217/500000),(229411/250000)),
    ((150893/250000),(846273/1000000)),
    ((348517/1000000),(718891/1000000)),
    ((377479/500000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage103Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor4.eval phys := by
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[4]),
    ((-1),[1])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hbf]

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.1]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor18 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor19 : Polynomial := [((-383611/1000000),[4,13]),
    ((-639389/1000000),[1,13]),
    ((383611/1000000),[12]),
    ((639389/1000000),[1]),
    ((1023/1000),[4,7]),
    ((-1023/1000),[6]),
    ((1023/1000),[6,13]),
    ((-1023/1000),[7,12])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (1,4,6)) ≤ (383611/1000000) := by
    let p : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (383611/1000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 1) (b := 6) (c := 8) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (1,4,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,4,9)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor20 : Polynomial := [((-172582733879/250000000000),[4,13]),
    ((-83167266121/250000000000),[2,13]),
    ((172582733879/250000000000),[12]),
    ((83167266121/250000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (172582733879/250000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (172582733879/250000000000)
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

def factor21 : Polynomial := [((-78696577053/125000000000),[]),
    ((-49178422947/125000000000),[2]),
    ((78696577053/125000000000),[3,4]),
    ((-78696577053/125000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (49178422947/125000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (49178422947/125000000000)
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

def factor22 : Polynomial := [((90977424567/250000000000),[4,7]),
    ((164772575433/250000000000),[3,4]),
    ((164772575433/250000000000),[7]),
    ((-90977424567/250000000000),[6]),
    ((-164772575433/250000000000),[]),
    ((-164772575433/250000000000),[3,6]),
    ((1023/1000),[6,11]),
    ((-1023/1000),[7,10]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor22.eval phys := by
  norm_num [factor22,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (3,6,8)) ≤ (90977424567/250000000000) := by
    let p : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (90977424567/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 9) (d := 4) (e := 6) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (3,4,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,4,6)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor23 : Polynomial := [((-140601252369/250000000000),[8,13]),
    ((140601252369/250000000000),[8]),
    ((-115148747631/250000000000),[4,13]),
    ((140601252369/250000000000),[9,12]),
    ((-140601252369/250000000000),[4,9]),
    ((115148747631/250000000000),[12]),
    ((1023/1000),[3,4]),
    ((-1023/1000),[]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor23.eval phys := by
  norm_num [factor23,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (3,4,7)) ≤ (115148747631/250000000000) := by
    let p : Polynomial := [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (115148747631/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 7) (b := 3) (c := 8) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (4,7,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (4,7,9)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor24 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-62093/200000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor24.eval phys := by
  norm_num [factor24,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context33.given := by
    have hn : Context33.given.all (Context33.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage103Areas.bound560 S ht hs'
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
    factor19,
    factor20,
    factor21,
    factor22,
    factor23,
    factor24]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor22_nonneg S ht hbox hs,
    factor23_nonneg S ht hbox hs,
    factor24_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(17537/100000)⟩,
    ⟨1,1,true,(57151/500000)⟩,
    ⟨2,4,true,(57151/500000)⟩,
    ⟨3,7,true,(4991/20000)⟩,
    ⟨4,9,true,(137657/1000000)⟩,
    ⟨5,6,true,(342187/1000000)⟩,
    ⟨6,2,false,(394919/500000)⟩,
    ⟨6,8,true,(210021/250000)⟩]

def state0 : Box := [((17537/100000),(576279/1000000)),
    ((57151/500000),(32/125)),
    ((36261/62500),(394919/500000)),
    ((84079/200000),(145043/250000)),
    ((57151/500000),(44883/125000)),
    ((686081/1000000),(989/1000)),
    ((342187/1000000),(248767/500000)),
    ((4991/20000),(446529/1000000)),
    ((210021/250000),(1)),
    ((137657/1000000),(135963/500000)),
    ((257217/500000),(229411/250000)),
    ((150893/250000),(846273/1000000)),
    ((348517/1000000),(718891/1000000)),
    ((377479/500000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,2,true,(583437/1000000)⟩,
    ⟨7,6,false,(124127/250000)⟩,
    ⟨7,7,false,(442783/1000000)⟩,
    ⟨8,10,false,(18239/20000)⟩,
    ⟨9,11,true,(608363/1000000)⟩,
    ⟨9,12,false,(712457/1000000)⟩,
    ⟨10,5,false,(246453/250000)⟩,
    ⟨11,11,false,(422261/500000)⟩]

def state1 : Box := [((17537/100000),(576279/1000000)),
    ((57151/500000),(32/125)),
    ((583437/1000000),(394919/500000)),
    ((84079/200000),(145043/250000)),
    ((57151/500000),(44883/125000)),
    ((686081/1000000),(246453/250000)),
    ((342187/1000000),(124127/250000)),
    ((4991/20000),(442783/1000000)),
    ((210021/250000),(1)),
    ((137657/1000000),(135963/500000)),
    ((257217/500000),(18239/20000)),
    ((608363/1000000),(422261/500000)),
    ((348517/1000000),(712457/1000000)),
    ((377479/500000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨11,12,true,(175883/500000)⟩,
    ⟨14,5,true,(686221/1000000)⟩,
    ⟨15,3,false,(579993/1000000)⟩,
    ⟨15,4,false,(44773/125000)⟩,
    ⟨17,2,false,(789753/1000000)⟩,
    ⟨18,0,false,(285807/500000)⟩,
    ⟨20,13,true,(385759/500000)⟩,
    ⟨21,10,true,(523461/1000000)⟩]

def state2 : Box := [((17537/100000),(285807/500000)),
    ((57151/500000),(32/125)),
    ((583437/1000000),(789753/1000000)),
    ((84079/200000),(579993/1000000)),
    ((57151/500000),(44773/125000)),
    ((686221/1000000),(246453/250000)),
    ((342187/1000000),(124127/250000)),
    ((4991/20000),(442783/1000000)),
    ((210021/250000),(1)),
    ((137657/1000000),(135963/500000)),
    ((523461/1000000),(18239/20000)),
    ((608363/1000000),(422261/500000)),
    ((175883/500000),(712457/1000000)),
    ((385759/500000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨22,10,true,(535439/1000000)⟩,
    ⟨24,3,true,(212307/500000)⟩,
    ⟨24,9,false,(33691/125000)⟩,
    ⟨0,0,true,(21929/125000)⟩,
    ⟨1,1,true,(2869/25000)⟩,
    ⟨2,4,true,(2869/25000)⟩,
    ⟨3,7,true,(62419/250000)⟩,
    ⟨4,9,true,(137779/1000000)⟩]

def state3 : Box := [((21929/125000),(285807/500000)),
    ((2869/25000),(32/125)),
    ((583437/1000000),(789753/1000000)),
    ((212307/500000),(579993/1000000)),
    ((2869/25000),(44773/125000)),
    ((686221/1000000),(246453/250000)),
    ((342187/1000000),(124127/250000)),
    ((62419/250000),(442783/1000000)),
    ((210021/250000),(1)),
    ((137779/1000000),(33691/125000)),
    ((535439/1000000),(18239/20000)),
    ((608363/1000000),(422261/500000)),
    ((175883/500000),(712457/1000000)),
    ((385759/500000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨5,6,true,(349251/1000000)⟩,
    ⟨6,2,false,(157939/200000)⟩,
    ⟨6,8,true,(842739/1000000)⟩,
    ⟨7,2,true,(297021/500000)⟩,
    ⟨7,6,false,(495351/1000000)⟩,
    ⟨7,7,false,(21603/50000)⟩,
    ⟨8,10,false,(113249/125000)⟩,
    ⟨9,11,true,(618389/1000000)⟩]

def state4 : Box := [((21929/125000),(285807/500000)),
    ((2869/25000),(32/125)),
    ((297021/500000),(157939/200000)),
    ((212307/500000),(579993/1000000)),
    ((2869/25000),(44773/125000)),
    ((686221/1000000),(246453/250000)),
    ((349251/1000000),(495351/1000000)),
    ((62419/250000),(21603/50000)),
    ((842739/1000000),(1)),
    ((137779/1000000),(33691/125000)),
    ((535439/1000000),(113249/125000)),
    ((618389/1000000),(422261/500000)),
    ((175883/500000),(712457/1000000)),
    ((385759/500000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨9,12,false,(700859/1000000)⟩,
    ⟨10,5,false,(967429/1000000)⟩,
    ⟨11,11,false,(210331/250000)⟩,
    ⟨11,12,true,(358463/1000000)⟩,
    ⟨14,5,true,(137269/200000)⟩,
    ⟨15,3,false,(23191/40000)⟩,
    ⟨15,4,false,(176739/500000)⟩,
    ⟨17,2,false,(789591/1000000)⟩]

def state5 : Box := [((21929/125000),(285807/500000)),
    ((2869/25000),(32/125)),
    ((297021/500000),(789591/1000000)),
    ((212307/500000),(23191/40000)),
    ((2869/25000),(176739/500000)),
    ((137269/200000),(967429/1000000)),
    ((349251/1000000),(495351/1000000)),
    ((62419/250000),(21603/50000)),
    ((842739/1000000),(1)),
    ((137779/1000000),(33691/125000)),
    ((535439/1000000),(113249/125000)),
    ((618389/1000000),(210331/250000)),
    ((358463/1000000),(700859/1000000)),
    ((385759/500000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨18,0,false,(552961/1000000)⟩,
    ⟨19,7,false,(374987/1000000)⟩,
    ⟨20,13,true,(779751/1000000)⟩,
    ⟨22,10,true,(555983/1000000)⟩,
    ⟨24,3,true,(428703/1000000)⟩,
    ⟨24,9,false,(26931/100000)⟩,
    ⟨0,0,true,(175507/1000000)⟩,
    ⟨1,1,true,(23487/200000)⟩]

def state6 : Box := [((175507/1000000),(552961/1000000)),
    ((23487/200000),(32/125)),
    ((297021/500000),(789591/1000000)),
    ((428703/1000000),(23191/40000)),
    ((2869/25000),(176739/500000)),
    ((137269/200000),(967429/1000000)),
    ((349251/1000000),(495351/1000000)),
    ((62419/250000),(374987/1000000)),
    ((842739/1000000),(1)),
    ((137779/1000000),(26931/100000)),
    ((555983/1000000),(113249/125000)),
    ((618389/1000000),(210331/250000)),
    ((358463/1000000),(700859/1000000)),
    ((779751/1000000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨2,4,true,(23487/200000)⟩,
    ⟨3,0,false,(445517/1000000)⟩,
    ⟨3,7,true,(124909/500000)⟩,
    ⟨4,9,true,(3459/25000)⟩,
    ⟨5,6,true,(71639/200000)⟩,
    ⟨6,2,false,(394657/500000)⟩,
    ⟨6,8,true,(13302/15625)⟩,
    ⟨7,2,true,(76561/125000)⟩]

def state7 : Box := [((175507/1000000),(445517/1000000)),
    ((23487/200000),(32/125)),
    ((76561/125000),(394657/500000)),
    ((428703/1000000),(23191/40000)),
    ((23487/200000),(176739/500000)),
    ((137269/200000),(967429/1000000)),
    ((71639/200000),(495351/1000000)),
    ((124909/500000),(374987/1000000)),
    ((13302/15625),(1)),
    ((3459/25000),(26931/100000)),
    ((555983/1000000),(113249/125000)),
    ((618389/1000000),(210331/250000)),
    ((358463/1000000),(700859/1000000)),
    ((779751/1000000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨7,6,false,(6117/12500)⟩,
    ⟨8,10,false,(35639/40000)⟩,
    ⟨9,11,true,(25333/40000)⟩,
    ⟨9,12,false,(10654/15625)⟩,
    ⟨10,5,false,(476937/500000)⟩,
    ⟨11,11,false,(83523/100000)⟩,
    ⟨11,12,true,(74213/200000)⟩,
    ⟨14,5,true,(686677/1000000)⟩]

def state8 : Box := [((175507/1000000),(445517/1000000)),
    ((23487/200000),(32/125)),
    ((76561/125000),(394657/500000)),
    ((428703/1000000),(23191/40000)),
    ((23487/200000),(176739/500000)),
    ((686677/1000000),(476937/500000)),
    ((71639/200000),(6117/12500)),
    ((124909/500000),(374987/1000000)),
    ((13302/15625),(1)),
    ((3459/25000),(26931/100000)),
    ((555983/1000000),(35639/40000)),
    ((25333/40000),(83523/100000)),
    ((74213/200000),(10654/15625)),
    ((779751/1000000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,3,false,(289251/500000)⟩,
    ⟨15,4,false,(348851/1000000)⟩,
    ⟨17,2,false,(157741/200000)⟩,
    ⟨20,13,true,(790887/1000000)⟩,
    ⟨22,10,true,(565069/1000000)⟩,
    ⟨24,3,true,(17953/40000)⟩,
    ⟨24,9,false,(268037/1000000)⟩,
    ⟨0,0,true,(35189/200000)⟩]

def state9 : Box := [((35189/200000),(445517/1000000)),
    ((23487/200000),(32/125)),
    ((76561/125000),(157741/200000)),
    ((17953/40000),(289251/500000)),
    ((23487/200000),(348851/1000000)),
    ((686677/1000000),(476937/500000)),
    ((71639/200000),(6117/12500)),
    ((124909/500000),(374987/1000000)),
    ((13302/15625),(1)),
    ((3459/25000),(268037/1000000)),
    ((565069/1000000),(35639/40000)),
    ((25333/40000),(83523/100000)),
    ((74213/200000),(10654/15625)),
    ((790887/1000000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨1,1,true,(29887/250000)⟩,
    ⟨2,4,true,(29887/250000)⟩,
    ⟨3,0,false,(87593/200000)⟩,
    ⟨3,7,true,(31319/125000)⟩,
    ⟨4,9,true,(6949/50000)⟩,
    ⟨5,6,true,(364541/1000000)⟩,
    ⟨6,2,false,(788407/1000000)⟩,
    ⟨6,8,true,(108293/125000)⟩]

def state10 : Box := [((35189/200000),(87593/200000)),
    ((29887/250000),(32/125)),
    ((76561/125000),(788407/1000000)),
    ((17953/40000),(289251/500000)),
    ((29887/250000),(348851/1000000)),
    ((686677/1000000),(476937/500000)),
    ((364541/1000000),(6117/12500)),
    ((31319/125000),(374987/1000000)),
    ((108293/125000),(1)),
    ((6949/50000),(268037/1000000)),
    ((565069/1000000),(35639/40000)),
    ((25333/40000),(83523/100000)),
    ((74213/200000),(10654/15625)),
    ((790887/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨7,2,true,(125327/200000)⟩,
    ⟨7,6,false,(483821/1000000)⟩,
    ⟨8,10,false,(216633/250000)⟩,
    ⟨9,11,true,(669283/1000000)⟩,
    ⟨9,12,false,(641169/1000000)⟩,
    ⟨10,5,false,(58213/62500)⟩,
    ⟨11,11,false,(82171/100000)⟩,
    ⟨11,12,true,(80151/200000)⟩]

def state11 : Box := [((35189/200000),(87593/200000)),
    ((29887/250000),(32/125)),
    ((125327/200000),(788407/1000000)),
    ((17953/40000),(289251/500000)),
    ((29887/250000),(348851/1000000)),
    ((686677/1000000),(58213/62500)),
    ((364541/1000000),(483821/1000000)),
    ((31319/125000),(374987/1000000)),
    ((108293/125000),(1)),
    ((6949/50000),(268037/1000000)),
    ((565069/1000000),(216633/250000)),
    ((669283/1000000),(82171/100000)),
    ((80151/200000),(641169/1000000)),
    ((790887/1000000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨11,13,true,(821537/1000000)⟩,
    ⟨14,5,true,(687467/1000000)⟩,
    ⟨15,3,false,(57749/100000)⟩,
    ⟨15,4,false,(325079/1000000)⟩,
    ⟨17,2,false,(787919/1000000)⟩,
    ⟨20,13,true,(102779/125000)⟩,
    ⟨22,10,true,(116749/200000)⟩,
    ⟨24,3,true,(89889/200000)⟩]

def state12 : Box := [((35189/200000),(87593/200000)),
    ((29887/250000),(32/125)),
    ((125327/200000),(787919/1000000)),
    ((89889/200000),(57749/100000)),
    ((29887/250000),(325079/1000000)),
    ((687467/1000000),(58213/62500)),
    ((364541/1000000),(483821/1000000)),
    ((31319/125000),(374987/1000000)),
    ((108293/125000),(1)),
    ((6949/50000),(268037/1000000)),
    ((116749/200000),(216633/250000)),
    ((669283/1000000),(82171/100000)),
    ((80151/200000),(641169/1000000)),
    ((102779/125000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨24,9,false,(10681/40000)⟩,
    ⟨0,0,true,(176293/1000000)⟩,
    ⟨1,1,true,(3079/25000)⟩,
    ⟨2,4,true,(3079/25000)⟩,
    ⟨3,0,false,(43037/100000)⟩,
    ⟨3,7,true,(6281/25000)⟩,
    ⟨4,9,true,(1399/10000)⟩,
    ⟨5,6,true,(377163/1000000)⟩]

def state13 : Box := [((176293/1000000),(43037/100000)),
    ((3079/25000),(32/125)),
    ((125327/200000),(787919/1000000)),
    ((89889/200000),(57749/100000)),
    ((3079/25000),(325079/1000000)),
    ((687467/1000000),(58213/62500)),
    ((377163/1000000),(483821/1000000)),
    ((6281/25000),(374987/1000000)),
    ((108293/125000),(1)),
    ((1399/10000),(10681/40000)),
    ((116749/200000),(216633/250000)),
    ((669283/1000000),(82171/100000)),
    ((80151/200000),(641169/1000000)),
    ((102779/125000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨6,2,false,(787473/1000000)⟩,
    ⟨6,8,true,(439063/500000)⟩,
    ⟨7,2,true,(65321/100000)⟩,
    ⟨7,5,true,(708841/1000000)⟩,
    ⟨7,6,false,(47521/100000)⟩,
    ⟨7,7,false,(45901/125000)⟩,
    ⟨8,10,false,(855491/1000000)⟩,
    ⟨9,10,true,(325533/500000)⟩]

def state14 : Box := [((176293/1000000),(43037/100000)),
    ((3079/25000),(32/125)),
    ((65321/100000),(787473/1000000)),
    ((89889/200000),(57749/100000)),
    ((3079/25000),(325079/1000000)),
    ((708841/1000000),(58213/62500)),
    ((377163/1000000),(47521/100000)),
    ((6281/25000),(45901/125000)),
    ((439063/500000),(1)),
    ((1399/10000),(10681/40000)),
    ((325533/500000),(855491/1000000)),
    ((669283/1000000),(82171/100000)),
    ((80151/200000),(641169/1000000)),
    ((102779/125000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨9,11,true,(347269/500000)⟩,
    ⟨9,12,false,(605467/1000000)⟩,
    ⟨10,5,false,(43721/50000)⟩,
    ⟨11,4,false,(301011/1000000)⟩,
    ⟨11,11,false,(807177/1000000)⟩,
    ⟨11,12,true,(13363/31250)⟩,
    ⟨11,13,true,(89709/100000)⟩,
    ⟨15,3,false,(2303/4000)⟩]

def state15 : Box := [((176293/1000000),(43037/100000)),
    ((3079/25000),(32/125)),
    ((65321/100000),(787473/1000000)),
    ((89889/200000),(2303/4000)),
    ((3079/25000),(301011/1000000)),
    ((708841/1000000),(43721/50000)),
    ((377163/1000000),(47521/100000)),
    ((6281/25000),(45901/125000)),
    ((439063/500000),(1)),
    ((1399/10000),(10681/40000)),
    ((325533/500000),(855491/1000000)),
    ((347269/500000),(807177/1000000)),
    ((13363/31250),(605467/1000000)),
    ((89709/100000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨17,2,false,(12291/15625)⟩,
    ⟨24,3,true,(90073/200000)⟩,
    ⟨24,9,false,(53057/200000)⟩,
    ⟨0,0,true,(44223/250000)⟩,
    ⟨1,1,true,(133327/1000000)⟩,
    ⟨2,4,true,(133327/1000000)⟩,
    ⟨3,0,false,(101121/250000)⟩,
    ⟨3,7,true,(252313/1000000)⟩]

def state16 : Box := [((44223/250000),(101121/250000)),
    ((133327/1000000),(32/125)),
    ((65321/100000),(12291/15625)),
    ((90073/200000),(2303/4000)),
    ((133327/1000000),(301011/1000000)),
    ((708841/1000000),(43721/50000)),
    ((377163/1000000),(47521/100000)),
    ((252313/1000000),(45901/125000)),
    ((439063/500000),(1)),
    ((1399/10000),(53057/200000)),
    ((325533/500000),(855491/1000000)),
    ((347269/500000),(807177/1000000)),
    ((13363/31250),(605467/1000000)),
    ((89709/100000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨4,9,true,(71177/500000)⟩,
    ⟨5,1,false,(45527/200000)⟩,
    ⟨5,6,true,(410381/1000000)⟩,
    ⟨5,7,false,(353383/1000000)⟩,
    ⟨6,2,false,(98177/125000)⟩,
    ⟨6,8,true,(450241/500000)⟩,
    ⟨7,2,true,(363157/500000)⟩,
    ⟨7,5,true,(388191/500000)⟩]

def state17 : Box := [((44223/250000),(101121/250000)),
    ((133327/1000000),(45527/200000)),
    ((363157/500000),(98177/125000)),
    ((90073/200000),(2303/4000)),
    ((133327/1000000),(301011/1000000)),
    ((388191/500000),(43721/50000)),
    ((410381/1000000),(47521/100000)),
    ((252313/1000000),(353383/1000000)),
    ((450241/500000),(1)),
    ((71177/500000),(53057/200000)),
    ((325533/500000),(855491/1000000)),
    ((347269/500000),(807177/1000000)),
    ((13363/31250),(605467/1000000)),
    ((89709/100000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨7,6,false,(452429/1000000)⟩,
    ⟨7,7,false,(149563/500000)⟩,
    ⟨8,10,false,(838557/1000000)⟩,
    ⟨9,3,false,(68193/125000)⟩,
    ⟨9,10,true,(375501/500000)⟩,
    ⟨9,11,true,(738843/1000000)⟩,
    ⟨9,12,false,(268617/500000)⟩,
    ⟨10,4,false,(224801/1000000)⟩]

def state18 : Box := [((44223/250000),(101121/250000)),
    ((133327/1000000),(45527/200000)),
    ((363157/500000),(98177/125000)),
    ((90073/200000),(68193/125000)),
    ((133327/1000000),(224801/1000000)),
    ((388191/500000),(43721/50000)),
    ((410381/1000000),(452429/1000000)),
    ((252313/1000000),(149563/500000)),
    ((450241/500000),(1)),
    ((71177/500000),(53057/200000)),
    ((375501/500000),(838557/1000000)),
    ((738843/1000000),(807177/1000000)),
    ((13363/31250),(268617/500000)),
    ((89709/100000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨10,5,false,(803719/1000000)⟩,
    ⟨10,12,true,(487857/1000000)⟩,
    ⟨10,13,false,(489953/500000)⟩,
    ⟨11,4,false,(16703/125000)⟩,
    ⟨11,10,false,(150913/200000)⟩,
    ⟨11,11,false,(739021/1000000)⟩,
    ⟨11,12,true,(536959/1000000)⟩,
    ⟨11,13,true,(97979/100000)⟩]

def state19 : Box := [((44223/250000),(101121/250000)),
    ((133327/1000000),(45527/200000)),
    ((363157/500000),(98177/125000)),
    ((90073/200000),(68193/125000)),
    ((133327/1000000),(16703/125000)),
    ((388191/500000),(803719/1000000)),
    ((410381/1000000),(452429/1000000)),
    ((252313/1000000),(149563/500000)),
    ((450241/500000),(1)),
    ((71177/500000),(53057/200000)),
    ((375501/500000),(150913/200000)),
    ((738843/1000000),(739021/1000000)),
    ((536959/1000000),(268617/500000)),
    ((97979/100000),(489953/500000))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def cuts20 : List Cut := [⟨12,8,false,(56723/62500)⟩,
    ⟨12,9,false,(75097/500000)⟩,
    ⟨12,10,true,(752527/1000000)⟩,
    ⟨13,1,false,(16703/125000)⟩,
    ⟨16,2,false,(92137/125000)⟩,
    ⟨16,3,true,(128273/250000)⟩,
    ⟨18,0,false,(5107/15625)⟩]

def state20 : Box := [((44223/250000),(5107/15625)),
    ((133327/1000000),(16703/125000)),
    ((363157/500000),(92137/125000)),
    ((128273/250000),(68193/125000)),
    ((133327/1000000),(16703/125000)),
    ((388191/500000),(803719/1000000)),
    ((410381/1000000),(452429/1000000)),
    ((252313/1000000),(149563/500000)),
    ((450241/500000),(56723/62500)),
    ((71177/500000),(75097/500000)),
    ((752527/1000000),(150913/200000)),
    ((738843/1000000),(739021/1000000)),
    ((536959/1000000),(268617/500000)),
    ((97979/100000),(489953/500000))]

theorem refine20 : refineBox factors state19 cuts20 = some state20 := by decide +kernel

def final : Box := state20

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context33.given) : Box.Holds initial phys := by
  have hs := Context33.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context33.given := by
    have hc : Context33.given.all (Context33.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage103Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context33.given) : Box.Holds final phys := by
  have hs := Context33.facts_hold S ht hgiven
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
  have h21 := refineBox_sound h20 hf refine20
  exact h21

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context33.given) : False := by
  have hs := Context33.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor23.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor23_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage104Coordinates
