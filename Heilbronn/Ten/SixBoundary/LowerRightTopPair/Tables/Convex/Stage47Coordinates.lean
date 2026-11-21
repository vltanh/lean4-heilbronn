module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context18
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage46Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage46Areas

/-! The coordinate refinements of stage 47 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage47Coordinates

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
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((25479/200000),(48943/100000)),
    ((8271/31250),(340203/500000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((240269/500000),(971863/1000000)),
    ((580549/1000000),(860529/1000000)),
    ((329341/1000000),(30977/40000)),
    ((133697/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true false false true) Stage46Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4]),
    ((-279/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((-279/1000),[]),
    ((1),[4])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,4)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,1,4)) (t := (0,1,4))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor3 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-279/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor15 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor16 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor17 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor18 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor19 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor20 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor21 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor22 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor22.eval phys := by
  norm_num [factor22,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor23 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor23.eval phys := by
  norm_num [factor23,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor24 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor24.eval phys := by
  norm_num [factor24,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor25 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor25.eval phys := by
  norm_num [factor25,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor26 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor26.eval phys := by
  norm_num [factor26,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor27 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor27.eval phys := by
  norm_num [factor27,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor28 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor28.eval phys := by
  norm_num [factor28,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor29 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor29.eval phys := by
  norm_num [factor29,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor30 : Polynomial := [((1),[2,5,6]),
    ((-1),[1,5,6]),
    ((-93/1000),[2]),
    ((-93/1000),[1])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor30.eval phys := by
  norm_num [factor30,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).1]

def factor31 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-19353/62500),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : 0 ≤ factor31.eval phys := by
  norm_num [factor31,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context17.given := by
    have hn : Context17.given.all (Context18.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage46Areas.bound38 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hv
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
    factor27,
    factor28,
    factor29,
    factor30,
    factor31]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context18.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor28_nonneg S ht hbox hs,
    factor29_nonneg S ht hbox hs,
    factor30_nonneg S ht hbox hs,
    factor31_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,1,true,(40699/250000)⟩,
    ⟨2,4,true,(279/1000)⟩,
    ⟨9,9,true,(147789/1000000)⟩,
    ⟨10,6,false,(26907/100000)⟩,
    ⟨11,12,true,(83369/250000)⟩,
    ⟨12,6,true,(136831/1000000)⟩,
    ⟨13,2,false,(393189/500000)⟩,
    ⟨13,8,true,(20439/25000)⟩]

def state0 : Box := [((33969/250000),(18223/31250)),
    ((40699/250000),(36207/100000)),
    ((135501/250000),(393189/500000)),
    ((13027/31250),(18223/31250)),
    ((279/1000),(36207/100000)),
    ((684289/1000000),(1)),
    ((136831/1000000),(26907/100000)),
    ((8271/31250),(340203/500000)),
    ((20439/25000),(1)),
    ((147789/1000000),(190039/500000)),
    ((240269/500000),(971863/1000000)),
    ((580549/1000000),(860529/1000000)),
    ((83369/250000),(30977/40000)),
    ((133697/200000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨14,12,true,(93/250)⟩,
    ⟨17,10,true,(610927/1000000)⟩,
    ⟨18,12,true,(219241/500000)⟩,
    ⟨18,13,true,(728293/1000000)⟩,
    ⟨19,10,false,(955189/1000000)⟩,
    ⟨20,11,true,(607339/1000000)⟩,
    ⟨20,12,false,(47433/62500)⟩,
    ⟨24,11,false,(806221/1000000)⟩]

def state1 : Box := [((33969/250000),(18223/31250)),
    ((40699/250000),(36207/100000)),
    ((135501/250000),(393189/500000)),
    ((13027/31250),(18223/31250)),
    ((279/1000),(36207/100000)),
    ((684289/1000000),(1)),
    ((136831/1000000),(26907/100000)),
    ((8271/31250),(340203/500000)),
    ((20439/25000),(1)),
    ((147789/1000000),(190039/500000)),
    ((610927/1000000),(955189/1000000)),
    ((607339/1000000),(806221/1000000)),
    ((219241/500000),(47433/62500)),
    ((728293/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨24,12,true,(103169/200000)⟩,
    ⟨25,10,true,(38191/62500)⟩,
    ⟨26,5,true,(689241/1000000)⟩,
    ⟨27,3,false,(9681/20000)⟩,
    ⟨28,1,false,(46297/200000)⟩,
    ⟨28,3,true,(27771/62500)⟩,
    ⟨29,2,false,(72343/100000)⟩,
    ⟨29,9,false,(8781/31250)⟩]

def state2 : Box := [((33969/250000),(18223/31250)),
    ((40699/250000),(46297/200000)),
    ((135501/250000),(72343/100000)),
    ((27771/62500),(9681/20000)),
    ((279/1000),(36207/100000)),
    ((689241/1000000),(1)),
    ((136831/1000000),(26907/100000)),
    ((8271/31250),(340203/500000)),
    ((20439/25000),(1)),
    ((147789/1000000),(8781/31250)),
    ((38191/62500),(955189/1000000)),
    ((607339/1000000),(806221/1000000)),
    ((103169/200000),(47433/62500)),
    ((728293/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨30,6,true,(14701/100000)⟩,
    ⟨31,11,true,(63401/100000)⟩,
    ⟨0,0,true,(165883/1000000)⟩,
    ⟨1,0,true,(181931/500000)⟩,
    ⟨1,4,true,(156483/500000)⟩,
    ⟨3,5,true,(153123/200000)⟩,
    ⟨4,7,true,(354813/1000000)⟩,
    ⟨5,7,true,(117173/250000)⟩]

def state3 : Box := [((181931/500000),(18223/31250)),
    ((40699/250000),(46297/200000)),
    ((135501/250000),(72343/100000)),
    ((27771/62500),(9681/20000)),
    ((156483/500000),(36207/100000)),
    ((153123/200000),(1)),
    ((14701/100000),(26907/100000)),
    ((117173/250000),(340203/500000)),
    ((20439/25000),(1)),
    ((147789/1000000),(8781/31250)),
    ((38191/62500),(955189/1000000)),
    ((63401/100000),(806221/1000000)),
    ((103169/200000),(47433/62500)),
    ((728293/1000000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,11,true,(173009/250000)⟩,
    ⟨7,7,false,(1031/1600)⟩,
    ⟨8,0,true,(47187/100000)⟩,
    ⟨8,7,false,(109723/200000)⟩,
    ⟨9,9,true,(165883/1000000)⟩,
    ⟨10,6,false,(105063/500000)⟩,
    ⟨12,6,true,(166483/1000000)⟩,
    ⟨13,2,false,(707701/1000000)⟩]

def state4 : Box := [((47187/100000),(18223/31250)),
    ((40699/250000),(46297/200000)),
    ((135501/250000),(707701/1000000)),
    ((27771/62500),(9681/20000)),
    ((156483/500000),(36207/100000)),
    ((153123/200000),(1)),
    ((166483/1000000),(105063/500000)),
    ((117173/250000),(109723/200000)),
    ((20439/25000),(1)),
    ((165883/1000000),(8781/31250)),
    ((38191/62500),(955189/1000000)),
    ((173009/250000),(806221/1000000)),
    ((103169/200000),(47433/62500)),
    ((728293/1000000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨13,8,true,(891087/1000000)⟩,
    ⟨15,5,true,(7847/10000)⟩,
    ⟨16,10,true,(306957/500000)⟩,
    ⟨17,10,true,(28797/40000)⟩,
    ⟨18,13,true,(193669/250000)⟩,
    ⟨19,8,false,(123491/125000)⟩,
    ⟨19,9,false,(277279/1000000)⟩,
    ⟨19,10,false,(163597/200000)⟩]

def state5 : Box := [((47187/100000),(18223/31250)),
    ((40699/250000),(46297/200000)),
    ((135501/250000),(707701/1000000)),
    ((27771/62500),(9681/20000)),
    ((156483/500000),(36207/100000)),
    ((7847/10000),(1)),
    ((166483/1000000),(105063/500000)),
    ((117173/250000),(109723/200000)),
    ((891087/1000000),(123491/125000)),
    ((165883/1000000),(277279/1000000)),
    ((28797/40000),(163597/200000)),
    ((173009/250000),(806221/1000000)),
    ((103169/200000),(47433/62500)),
    ((193669/250000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨20,10,true,(751139/1000000)⟩,
    ⟨20,11,true,(190153/250000)⟩,
    ⟨20,12,false,(18027/31250)⟩,
    ⟨20,13,false,(447997/500000)⟩,
    ⟨21,5,false,(61633/62500)⟩,
    ⟨22,5,false,(29589/31250)⟩,
    ⟨22,13,false,(221097/250000)⟩,
    ⟨23,13,true,(48757/62500)⟩]

def state6 : Box := [((47187/100000),(18223/31250)),
    ((40699/250000),(46297/200000)),
    ((135501/250000),(707701/1000000)),
    ((27771/62500),(9681/20000)),
    ((156483/500000),(36207/100000)),
    ((7847/10000),(29589/31250)),
    ((166483/1000000),(105063/500000)),
    ((117173/250000),(109723/200000)),
    ((891087/1000000),(123491/125000)),
    ((165883/1000000),(277279/1000000)),
    ((751139/1000000),(163597/200000)),
    ((190153/250000),(806221/1000000)),
    ((103169/200000),(18027/31250)),
    ((48757/62500),(221097/250000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def final : Box := state6

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context18.given) : Box.Holds initial phys := by
  have hs := Context18.facts_hold S ht hgiven
  have hstart := S.coarse_box true false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context17.given := by
    have hc : Context17.given.all (Context18.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage46Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context18.given) : Box.Holds final phys := by
  have hs := Context18.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  have h7 := refineBox_sound h6 hf refine6
  exact h7

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context18.given) : False := by
  have hs := Context18.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor24.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor24_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage47Coordinates
