module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context53
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage143Coordinates

/-! The coordinate refinements of stage 144 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage144Coordinates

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

def initial : Box := [((3197/25000),(144169/250000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((305231/1000000),(556689/1000000)),
    ((2761/12500),(261217/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(185913/500000)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage143Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-93/1000),[]),
    ((1),[4])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,4)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,1,4)) (t := (0,1,4))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor1 : Polynomial := [((-93/1000),[]),
    ((1),[1])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,5)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,1,5)) (t := (0,1,5))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor2 : Polynomial := [((-93/1000),[]),
    ((1),[3])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,6)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,1,3)) (t := (0,1,6))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor3 : Polynomial := [((-93/1000),[]),
    ((1),[2])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,2,4)) (t := (0,2,6))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor4 : Polynomial := [((907/1000),[]),
    ((-1),[0])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,3,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,3,4)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,3,4)) (t := (0,3,4))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor5 : Polynomial := [((-93/1000),[]),
    ((1),[5])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,2,6)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (1,2,5)) (t := (1,2,6))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor6 : Polynomial := [((907/1000),[]),
    ((-1),[1])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,3,6)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (1,3,4)) (t := (1,3,6))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor7 : Polynomial := [((907/1000),[]),
    ((-1),[4])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (2,3,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,4)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (2,3,4)) (t := (2,3,4))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor8 : Polynomial := [((907/1000),[]),
    ((-1),[3])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,4,5)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (3,4,5)) (t := (3,4,5))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.2.2.2.2.2
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor9 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor10 : Polynomial := [((1),[5]),
    ((-1),[3])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [heh]

def factor11 : Polynomial := [((1),[4]),
    ((-1),[1])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hbf]

def factor12 : Polynomial := [((1),[2]),
    ((-1),[4])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hfc]

def factor13 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor14 : Polynomial := [((1),[2,5]),
    ((-1),[0,1]),
    ((-279/625),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.domain.quad_checked hs (q := (5,0,1,2)) (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,quadCost,Nine.QuadrilateralHull.quadArea,sarea] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((407/500),[]),
    ((-1),[2,5]),
    ((1),[4,5]),
    ((1),[2,3]),
    ((-1),[3,4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.upper_quad_cap]

def factor16 : Polynomial := [((721/1000),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost false ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor18 : Polynomial := [((-93/250),[]),
    ((-1),[1]),
    ((1),[4]),
    ((1),[3]),
    ((-1),[3,4])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.top_right_budget (S.right_cost)]

def factor19 : Polynomial := [((1),[8]),
    ((-1),[2]),
    ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.1]

def factor20 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.1]

def factor21 : Polynomial := [((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.1]

def factor22 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor22.eval phys := by
  norm_num [factor22,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor23 : Polynomial := [((4439/8000),[2,5]),
    ((-5927/8000),[1,5]),
    ((-5927/8000),[0,2]),
    ((1483/1600),[0,1])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor23.eval phys := by
  norm_num [factor23,IntervalCertificate.Polynomial.eval,physical]
  have hC := (hbox 2).2
  have hH := (hbox 5).2
  norm_num [initial,Box.lower,Box.upper,physical] at hC hH
  obtain ⟨ha₀,hah,_,hb₀,hbc,_,_,_,_,_⟩ := S.anchors
  have hprod : h*c ≤ (6671/8000) := by
    nlinarith only [mul_le_mul hH hC (hb₀.trans hbc).le (by norm_num)]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  have harea := (S.central_strip ha hb).2.2
  have hscale := mul_le_mul_of_nonneg_right hprod
    (mul_nonneg (sub_pos.mpr hah).le (sub_pos.mpr hbc).le)
  nlinarith only [harea,hscale]

def factor24 : Polynomial := [((5927/6671),[]),
    ((-1),[6]),
    ((-1),[7])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor24.eval phys := by
  norm_num [factor24,IntervalCertificate.Polynomial.eval,physical]
  have hC := (hbox 2).2
  have hH := (hbox 5).2
  norm_num [initial,Box.lower,Box.upper,physical] at hC hH
  obtain ⟨ha₀,hah,_,hb₀,hbc,_,_,_,_,_⟩ := S.anchors
  have hprod : h*c ≤ (6671/8000) := by
    nlinarith only [mul_le_mul hH hC (hb₀.trans hbc).le (by norm_num)]
  have hs' := S.lower_sum hprod
  norm_num at hs'
  linarith only [hs']

def factor25 : Polynomial := [((1),[6]),
    ((-29155841/242413000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor25.eval phys := by
  norm_num [factor25,IntervalCertificate.Polynomial.eval,physical]
  have hC := (hbox 2).2
  have hH := (hbox 5).2
  norm_num [initial,Box.lower,Box.upper,physical] at hC hH
  obtain ⟨ha₀,hah,_,hb₀,hbc,_,_,_,_,_⟩ := S.anchors
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  have hL := (hbox 1).1
  norm_num [initial,Box.lower,Box.upper,physical] at hL
  have hg := LowerUpperPairSide.central_coordinate_floor hH hC hL (by norm_num)
    hbc (by norm_num) (S.free_open 0).1.le (S.central_strip ha hb).1
  norm_num at hg
  linarith only [hg]

def factor26 : Polynomial := [((1),[7]),
    ((-20978568/145447813),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor26.eval phys := by
  norm_num [factor26,IntervalCertificate.Polynomial.eval,physical]
  have hC := (hbox 2).2
  have hH := (hbox 5).2
  norm_num [initial,Box.lower,Box.upper,physical] at hC hH
  obtain ⟨ha₀,hah,_,hb₀,hbc,_,_,_,_,_⟩ := S.anchors
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  have hL := (hbox 0).1
  norm_num [initial,Box.lower,Box.upper,physical] at hL
  have hg := LowerUpperPairSide.central_coordinate_floor hC hH hL (by norm_num)
    hah (by norm_num) (S.free_open 0).2.2.1.le (S.central_strip ha hb).2.1
  norm_num at hg
  linarith only [hg]

def factor27 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor27.eval phys := by
  norm_num [factor27,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor28 : Polynomial := [((43447045859/7750000000),[12]),
    ((-1),[]),
    ((-27947045859/7750000000),[4]),
    ((-1),[10])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor28.eval phys := by
  norm_num [factor28,IntervalCertificate.Polynomial.eval,physical]
  have hE := (hbox 3).1
  have hF := (hbox 4).1
  norm_num [initial,Box.lower,Box.upper,physical] at hE hF
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  have hm := mul_le_mul (sub_le_sub_left hE 1) (sub_le_sub_left hF 1)
    (sub_nonneg.mpr (hfc.trans_lt hc).le) (by norm_num)
  have hcap : sarea (f,1) (1,e) (X 2) ≤ (43447045859/7750000000)*(93/1000) := by
    nlinarith only [S.top_area_bound (S.free_open 2).mem,hm]
  nlinarith only [(S.weighted_top ht hcap).1]

def factor29 : Polynomial := [((27947045859/7750000000),[]),
    ((1),[4]),
    ((1),[10]),
    ((-43447045859/7750000000),[12])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor29.eval phys := by
  norm_num [factor29,IntervalCertificate.Polynomial.eval,physical]
  have hE := (hbox 3).1
  have hF := (hbox 4).1
  norm_num [initial,Box.lower,Box.upper,physical] at hE hF
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  have hm := mul_le_mul (sub_le_sub_left hE 1) (sub_le_sub_left hF 1)
    (sub_nonneg.mpr (hfc.trans_lt hc).le) (by norm_num)
  have hcap : sarea (f,1) (1,e) (X 2) ≤ (43447045859/7750000000)*(93/1000) := by
    nlinarith only [S.top_area_bound (S.free_open 2).mem,hm]
  nlinarith only [(S.weighted_top ht hcap).2.1]

def factor30 : Polynomial := [((43447045859/7750000000),[13]),
    ((-1),[]),
    ((-27947045859/7750000000),[3]),
    ((-1),[11])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor30.eval phys := by
  norm_num [factor30,IntervalCertificate.Polynomial.eval,physical]
  have hE := (hbox 3).1
  have hF := (hbox 4).1
  norm_num [initial,Box.lower,Box.upper,physical] at hE hF
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  have hm := mul_le_mul (sub_le_sub_left hE 1) (sub_le_sub_left hF 1)
    (sub_nonneg.mpr (hfc.trans_lt hc).le) (by norm_num)
  have hcap : sarea (f,1) (1,e) (X 2) ≤ (43447045859/7750000000)*(93/1000) := by
    nlinarith only [S.top_area_bound (S.free_open 2).mem,hm]
  nlinarith only [(S.weighted_top ht hcap).2.2.1]

def factor31 : Polynomial := [((7609247/25000000),[1,9]),
    ((20290753/25000000),[0,1]),
    ((-20290753/25000000),[0,8]),
    ((-279/250),[1,5]),
    ((279/250),[5,8])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor31.eval phys := by
  norm_num [factor31,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,1,5)) ≤ (7609247/25000000) := by
    let p : Polynomial := [((1),[1,5]),
    ((-1),[0,1])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (7609247/25000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := LowerUpperPairSide.opposite_triangle_support S.domain hs 0 1 7 5 true [6] [6] [6]
    (12) (3) (3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,7)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,7)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor32 : Polynomial := [((-240989990853/500000000000),[5]),
    ((240989990853/500000000000),[0]),
    ((279/250),[5,8]),
    ((-279/250),[0,8])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor32.eval phys := by
  norm_num [factor32,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (3,5,7)) ≤ (317010009147/500000000000) := by
    let p : Polynomial := [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (317010009147/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := LowerUpperPairSide.opposite_triangle_support S.domain hs 3 5 0 7 true [6] [6] [6]
    (12) (3) (3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,3,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,3,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor33 : Polynomial := [((-150904680609/250000000000),[1,7]),
    ((150904680609/250000000000),[0,1]),
    ((104845319391/250000000000),[0,6]),
    ((-1023/1000),[0,2]),
    ((1023/1000),[2,7])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor33.eval phys := by
  norm_num [factor33,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,1,2)) ≤ (104845319391/250000000000) := by
    let p : Polynomial := [((-1),[0,1]),
    ((1),[0,2])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (104845319391/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 6) (e := 0) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,6)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor34 : Polynomial := [((-176938741037/250000000000),[1,5]),
    ((176938741037/250000000000),[0,1]),
    ((-1023/1000),[0,6]),
    ((1023/1000),[5,6])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor34.eval phys := by
  norm_num [factor34,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,1,6)) ≤ (78811258963/250000000000) := by
    let p : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (78811258963/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 1) (b := 6) (c := 4) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor35 : Polynomial := [((-176938741037/250000000000),[1]),
    ((176938741037/250000000000),[0,1]),
    ((78811258963/250000000000),[0,4]),
    ((-1023/1000),[0,6]),
    ((-1023/1000),[4,7]),
    ((1023/1000),[6])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor35.eval phys := by
  norm_num [factor35,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,1,6)) ≤ (78811258963/250000000000) := by
    let p : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (78811258963/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 1) (b := 6) (c := 8) (d := 4) (e := 0) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,4)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,4)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor36 : Polynomial := [((-176938741037/250000000000),[1,13]),
    ((176938741037/250000000000),[0,1]),
    ((78811258963/250000000000),[0,12]),
    ((-1023/1000),[0,6]),
    ((1023/1000),[6,13]),
    ((-1023/1000),[7,12])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor36.eval phys := by
  norm_num [factor36,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,1,6)) ≤ (78811258963/250000000000) := by
    let p : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (78811258963/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 1) (b := 6) (c := 8) (d := 9) (e := 0) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,9)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor37 : Polynomial := [((-85954290703/125000000000),[13]),
    ((85954290703/125000000000),[2,13]),
    ((85954290703/125000000000),[3,12]),
    ((41920709297/125000000000),[2,3]),
    ((-1023/1000),[3,4]),
    ((1023/1000),[]),
    ((-1023/1000),[2])]

theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor37.eval phys := by
  norm_num [factor37,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (3,4,9)) ≤ (41920709297/125000000000) := by
    let p : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1),[]),
    ((-1),[3,12])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (41920709297/125000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 9) (b := 4) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,3,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,9)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor38 : Polynomial := [((-261439597089/500000000000),[2]),
    ((-250060402911/500000000000),[1]),
    ((1023/1000),[1,3]),
    ((1023/1000),[]),
    ((-1023/1000),[3,4])]

theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor38.eval phys := by
  norm_num [factor38,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (1,2,3)) ≤ (250060402911/500000000000) := by
    let p : Polynomial := [((1),[2,3]),
    ((-1),[1,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (250060402911/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 8) (d := 4) (e := 1) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (1,2,4)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,2,4)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor39 : Polynomial := [((63220409003/125000000000),[4,5]),
    ((64654590997/125000000000),[1,5]),
    ((-64654590997/125000000000),[1]),
    ((-1023/1000),[5,6]),
    ((-1023/1000),[4,7]),
    ((1023/1000),[6])]

theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor39.eval phys := by
  norm_num [factor39,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (1,5,6)) ≤ (63220409003/125000000000) := by
    let p : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (63220409003/125000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 1) (b := 6) (c := 8) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (1,4,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,4,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor40 : Polynomial := [((-582784824503/1000000000000),[7]),
    ((-440215175497/1000000000000),[2,7]),
    ((582784824503/1000000000000),[3,6]),
    ((-582784824503/1000000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[6,11]),
    ((1023/1000),[7,10])]

theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor40.eval phys := by
  norm_num [factor40,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (440215175497/1000000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (440215175497/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 4) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,3,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,6)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor41 : Polynomial := [((-880090923/1562500000),[6,13]),
    ((880090923/1562500000),[6]),
    ((-718346577/1562500000),[4,13]),
    ((880090923/1562500000),[7,12]),
    ((-880090923/1562500000),[4,7]),
    ((718346577/1562500000),[12]),
    ((-1023/1000),[2]),
    ((1023/1000),[2,13])]

theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor41.eval phys := by
  norm_num [factor41,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,4,6)) ≤ (718346577/1562500000) := by
    let p : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (718346577/1562500000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 6) (b := 2) (c := 3) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (4,6,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (4,6,9)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor42 : Polynomial := [((-341897874119/500000000000),[9]),
    ((169602125881/500000000000),[5,8]),
    ((-169602125881/500000000000),[5]),
    ((341897874119/500000000000),[3,8]),
    ((1023/1000),[7]),
    ((-1023/1000),[3,6]),
    ((1023/1000),[6,9]),
    ((-1023/1000),[7,8])]

theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor42.eval phys := by
  norm_num [factor42,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (3,5,6)) ≤ (341897874119/500000000000) := by
    let p : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (341897874119/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (3,5,7)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,5,7)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor43 : Polynomial := [((36093904393/62500000000),[8,13]),
    ((27843595607/62500000000),[3,8]),
    ((-36093904393/62500000000),[13]),
    ((-36093904393/62500000000),[9,12]),
    ((-27843595607/62500000000),[9]),
    ((36093904393/62500000000),[3,12]),
    ((-1023/1000),[3,6]),
    ((1023/1000),[7]),
    ((-1023/1000),[7,8]),
    ((1023/1000),[6,9])]

theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor43.eval phys := by
  norm_num [factor43,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (3,6,9)) ≤ (27843595607/62500000000) := by
    let p : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (27843595607/62500000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 9) (b := 6) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (3,7,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,7,9)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor44 : Polynomial := [((194489990853/500000000000),[4,9]),
    ((194489990853/500000000000),[5,8]),
    ((317010009147/500000000000),[4,5]),
    ((-194489990853/500000000000),[8]),
    ((-1023/1000),[5]),
    ((-1023/1000),[3,4]),
    ((1023/1000),[])]

theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor44.eval phys := by
  norm_num [factor44,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (3,5,7)) ≤ (317010009147/500000000000) := by
    let p : Polynomial := [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (317010009147/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 7) (b := 3) (c := 8) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (4,5,7)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (4,5,7)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor45 : Polynomial := [((-317027903979/500000000000),[8,13]),
    ((317027903979/500000000000),[7,8]),
    ((-194472096021/500000000000),[6,13]),
    ((317027903979/500000000000),[9,12]),
    ((-317027903979/500000000000),[6,9]),
    ((194472096021/500000000000),[7,12]),
    ((1023/1000),[3,6]),
    ((-1023/1000),[7]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor45.eval phys := by
  norm_num [factor45,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (3,6,7)) ≤ (194472096021/500000000000) := by
    let p : Polynomial := [((1),[6,9]),
    ((-1),[3,6]),
    ((-1),[9]),
    ((-1),[7,8]),
    ((1),[7]),
    ((1),[3,8])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (194472096021/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 7) (b := 3) (c := 8) (d := 9) (e := 6) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (6,7,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (6,7,9)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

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
    factor31,
    factor32,
    factor33,
    factor34,
    factor35,
    factor36,
    factor37,
    factor38,
    factor39,
    factor40,
    factor41,
    factor42,
    factor43,
    factor44,
    factor45]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor32_nonneg S ht hbox hs,
    factor33_nonneg S ht hbox hs,
    factor34_nonneg S ht hbox hs,
    factor35_nonneg S ht hbox hs,
    factor36_nonneg S ht hbox hs,
    factor37_nonneg S ht hbox hs,
    factor38_nonneg S ht hbox hs,
    factor39_nonneg S ht hbox hs,
    factor40_nonneg S ht hbox hs,
    factor41_nonneg S ht hbox hs,
    factor42_nonneg S ht hbox hs,
    factor43_nonneg S ht hbox hs,
    factor44_nonneg S ht hbox hs,
    factor45_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩


def final : Box := initial

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context53.given) : Box.Holds initial phys := by
  have hs := Context53.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context53.given := by
    have hc : Context53.given.all (Context53.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage143Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context53.given) : Box.Holds final phys := by
  have hs := Context53.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven

  exact h0

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage144Coordinates
