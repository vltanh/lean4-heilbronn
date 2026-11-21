module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context22
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage67Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage67Areas

/-! The coordinate refinements of stage 68 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage68Coordinates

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

def initial : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(236279/500000)),
    ((142987/500000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((8141/15625),(194229/200000)),
    ((70941/125000),(429739/500000)),
    ((64533/200000),(769437/1000000)),
    ((730521/1000000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage67Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4]),
    ((-279/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor15 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor16 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor17 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor18 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor19 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor20 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor21 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor22 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor22.eval phys := by
  norm_num [factor22,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.1]

def factor23 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor23.eval phys := by
  norm_num [factor23,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor24 : Polynomial := [((1),[2,5,6]),
    ((-1),[1,5,6]),
    ((-93/1000),[2]),
    ((-93/1000),[1])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor24.eval phys := by
  norm_num [factor24,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).1]

def factor25 : Polynomial := [((-22228099963/31250000000),[4,13]),
    ((-9740650037/31250000000),[2,13]),
    ((22228099963/31250000000),[12]),
    ((9740650037/31250000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor25.eval phys := by
  norm_num [factor25,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (22228099963/31250000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (22228099963/31250000000)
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

def factor26 : Polynomial := [((-77141040079/125000000000),[]),
    ((-50733959921/125000000000),[2]),
    ((77141040079/125000000000),[3,4]),
    ((-77141040079/125000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor26.eval phys := by
  norm_num [factor26,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (50733959921/125000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (50733959921/125000000000)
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

def factor27 : Polynomial := [((1),[10,13]),
    ((-1),[0,10]),
    ((-1),[11,12]),
    ((1),[0,12]),
    ((-310951/1000000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : 0 ≤ factor27.eval phys := by
  norm_num [factor27,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context21.given := by
    have hn : Context21.given.all (Context22.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage67Areas.bound70 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hv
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
    factor24,
    factor25,
    factor26,
    factor27]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context22.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor25_nonneg S ht hbox hs,
    factor26_nonneg S ht hbox hs,
    factor27_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(216837/1000000)⟩,
    ⟨0,1,true,(40699/250000)⟩,
    ⟨0,4,true,(295441/1000000)⟩,
    ⟨3,7,true,(334289/1000000)⟩,
    ⟨5,7,true,(44593/125000)⟩,
    ⟨7,9,true,(147789/1000000)⟩,
    ⟨8,6,false,(120123/500000)⟩,
    ⟨9,12,true,(70539/200000)⟩]

def state0 : Box := [((216837/1000000),(18223/31250)),
    ((40699/250000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((295441/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(120123/500000)),
    ((44593/125000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((147789/1000000),(190039/500000)),
    ((8141/15625),(194229/200000)),
    ((70941/125000),(429739/500000)),
    ((70539/200000),(769437/1000000)),
    ((730521/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨10,2,false,(393189/500000)⟩,
    ⟨10,8,true,(20439/25000)⟩,
    ⟨11,12,true,(388441/1000000)⟩,
    ⟨12,7,false,(363141/500000)⟩,
    ⟨13,10,true,(124941/200000)⟩,
    ⟨13,11,true,(572743/1000000)⟩,
    ⟨14,12,true,(454923/1000000)⟩,
    ⟨14,13,true,(739689/1000000)⟩]

def state1 : Box := [((216837/1000000),(18223/31250)),
    ((40699/250000),(32/125)),
    ((135501/250000),(393189/500000)),
    ((13027/31250),(18223/31250)),
    ((295441/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(120123/500000)),
    ((44593/125000),(363141/500000)),
    ((20439/25000),(1)),
    ((147789/1000000),(190039/500000)),
    ((124941/200000),(194229/200000)),
    ((572743/1000000),(429739/500000)),
    ((454923/1000000),(769437/1000000)),
    ((739689/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨15,10,false,(238619/250000)⟩,
    ⟨16,11,true,(614443/1000000)⟩,
    ⟨16,12,false,(378341/500000)⟩,
    ⟨17,11,false,(798371/1000000)⟩,
    ⟨17,12,true,(10733/20000)⟩,
    ⟨17,13,true,(14847/20000)⟩,
    ⟨18,10,true,(649409/1000000)⟩,
    ⟨19,5,true,(689241/1000000)⟩]

def state2 : Box := [((216837/1000000),(18223/31250)),
    ((40699/250000),(32/125)),
    ((135501/250000),(393189/500000)),
    ((13027/31250),(18223/31250)),
    ((295441/1000000),(36207/100000)),
    ((689241/1000000),(1)),
    ((61123/500000),(120123/500000)),
    ((44593/125000),(363141/500000)),
    ((20439/25000),(1)),
    ((147789/1000000),(190039/500000)),
    ((649409/1000000),(238619/250000)),
    ((614443/1000000),(798371/1000000)),
    ((10733/20000),(378341/500000)),
    ((14847/20000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨20,3,false,(472011/1000000)⟩,
    ⟨21,1,false,(211883/1000000)⟩,
    ⟨21,3,true,(27771/62500)⟩,
    ⟨22,9,false,(379011/1000000)⟩,
    ⟨23,2,false,(17829/25000)⟩,
    ⟨23,9,false,(268953/1000000)⟩,
    ⟨24,6,true,(74009/500000)⟩,
    ⟨25,13,true,(799477/1000000)⟩]

def state3 : Box := [((216837/1000000),(18223/31250)),
    ((40699/250000),(211883/1000000)),
    ((135501/250000),(17829/25000)),
    ((27771/62500),(472011/1000000)),
    ((295441/1000000),(36207/100000)),
    ((689241/1000000),(1)),
    ((74009/500000),(120123/500000)),
    ((44593/125000),(363141/500000)),
    ((20439/25000),(1)),
    ((147789/1000000),(268953/1000000)),
    ((649409/1000000),(238619/250000)),
    ((614443/1000000),(798371/1000000)),
    ((10733/20000),(378341/500000)),
    ((799477/1000000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨26,10,true,(66467/100000)⟩,
    ⟨27,10,true,(334749/500000)⟩,
    ⟨0,0,true,(446889/1000000)⟩,
    ⟨0,4,true,(326979/1000000)⟩,
    ⟨1,0,false,(561079/1000000)⟩,
    ⟨1,1,true,(168139/1000000)⟩,
    ⟨1,5,true,(88581/100000)⟩,
    ⟨2,7,true,(105097/250000)⟩]

def state4 : Box := [((446889/1000000),(561079/1000000)),
    ((168139/1000000),(211883/1000000)),
    ((135501/250000),(17829/25000)),
    ((27771/62500),(472011/1000000)),
    ((326979/1000000),(36207/100000)),
    ((88581/100000),(1)),
    ((74009/500000),(120123/500000)),
    ((105097/250000),(363141/500000)),
    ((20439/25000),(1)),
    ((147789/1000000),(268953/1000000)),
    ((334749/500000),(238619/250000)),
    ((614443/1000000),(798371/1000000)),
    ((10733/20000),(378341/500000)),
    ((799477/1000000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨3,7,true,(21571/40000)⟩,
    ⟨4,6,true,(24237/125000)⟩,
    ⟨4,7,false,(37447/62500)⟩,
    ⟨5,0,false,(472979/1000000)⟩,
    ⟨5,7,true,(289181/500000)⟩,
    ⟨5,10,true,(824153/1000000)⟩,
    ⟨5,11,false,(44799/62500)⟩]

def state5 : Box := [((446889/1000000),(472979/1000000)),
    ((168139/1000000),(211883/1000000)),
    ((135501/250000),(17829/25000)),
    ((27771/62500),(472011/1000000)),
    ((326979/1000000),(36207/100000)),
    ((88581/100000),(1)),
    ((24237/125000),(120123/500000)),
    ((289181/500000),(37447/62500)),
    ((20439/25000),(1)),
    ((147789/1000000),(268953/1000000)),
    ((824153/1000000),(238619/250000)),
    ((614443/1000000),(44799/62500)),
    ((10733/20000),(378341/500000)),
    ((799477/1000000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def final : Box := state5

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context22.given) : Box.Holds initial phys := by
  have hs := Context22.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context21.given := by
    have hc : Context21.given.all (Context22.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage67Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context22.given) : Box.Holds final phys := by
  have hs := Context22.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  exact h6

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context22.given) : False := by
  have hs := Context22.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor6.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor6_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage68Coordinates
