module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage53Coordinates

/-! The coordinate refinements of stage 54 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage54Coordinates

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

def initial : Box := [((129811/1000000),(388587/1000000)),
    ((107569/1000000),(165751/500000)),
    ((305761/500000),(82399/100000)),
    ((208419/500000),(164547/250000)),
    ((107569/1000000),(370643/1000000)),
    ((706103/1000000),(994367/1000000)),
    ((80953/250000),(117203/250000)),
    ((315753/1000000),(98147/200000)),
    ((207359/250000),(1)),
    ((129811/1000000),(418793/1000000)),
    ((800419/1000000),(1)),
    ((15173/20000),(1)),
    ((213259/500000),(763149/1000000)),
    ((337909/500000),(895791/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage53Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-93/1000),[]),
    ((1),[3])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,3)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,1,3)) (t := (0,1,3))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor1 : Polynomial := [((-93/1000),[]),
    ((1),[4])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,4)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,1,4)) (t := (0,1,4))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor2 : Polynomial := [((-93/1000),[]),
    ((1),[2])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,2,4)) (t := (0,2,6))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor3 : Polynomial := [((907/1000),[]),
    ((-1),[0])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,3,6)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (0,3,4)) (t := (0,3,6))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor4 : Polynomial := [((-93/1000),[]),
    ((1),[5])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,2,6)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (1,2,5)) (t := (1,2,6))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor5 : Polynomial := [((907/1000),[]),
    ((-1),[1])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,3,6)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (1,3,4)) (t := (1,3,6))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor6 : Polynomial := [((907/1000),[]),
    ((-1),[4])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (2,3,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,4)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (2,3,4)) (t := (2,3,4))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.2.2.2.2.1
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor7 : Polynomial := [((907/1000),[]),
    ((-1),[3])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have hcost := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,4,5)) (sg := true) (by decide +kernel))] at hcost
  have hc := triangleInAnchor_cap hs (cap := (3,4,5)) (t := (3,4,5))
    (by decide +kernel) (by decide +kernel)
  have hv := S.anchor_caps.2.2.2.2.2.2.2.2.2.2.2
  norm_num [pointAt,cloud,Bracket.eval,triangleCost,σ] at hc hv hcost
  linarith only [hcost.trans hc,hv]

def factor8 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor9 : Polynomial := [((1),[5]),
    ((-1),[3])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [heh]

def factor10 : Polynomial := [((1),[4]),
    ((-1),[1])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hbf]

def factor11 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor12 : Polynomial := [((407/500),[]),
    ((-1),[2,5]),
    ((1),[4,5]),
    ((1),[2,3]),
    ((-1),[3,4])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.upper_quad_cap]

def factor13 : Polynomial := [((721/1000),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost false ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor14 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor15 : Polynomial := [((-93/250),[]),
    ((-1),[1]),
    ((1),[4]),
    ((1),[3]),
    ((-1),[3,4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.top_right_budget (S.right_cost)]

def factor16 : Polynomial := [((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.1]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor18 : Polynomial := [((907/1000),[]),
    ((-1),[6]),
    ((-1),[7])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,_,_,_,_,hc,_,_,_,_⟩ := S.anchors
  have hh := (S.lower_caps (C := 1) hc.le).2
  norm_num at hh
  linarith only [hh]

def factor19 : Polynomial := [((72634846433/81934846433),[]),
    ((-1),[6]),
    ((-1),[7])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hC := (hbox 2).2
  have hH := (hbox 5).2
  norm_num [initial,Box.lower,Box.upper,physical] at hC hH
  obtain ⟨ha₀,hah,_,hb₀,hbc,_,_,_,_,_⟩ := S.anchors
  have hprod : h*c ≤ (81934846433/100000000000) := by
    nlinarith only [mul_le_mul hH hC (hb₀.trans hbc).le (by norm_num)]
  have hs' := S.lower_sum hprod
  norm_num at hs'
  linarith only [hs']

def factor20 : Polynomial := [((1),[6]),
    ((-28878329000/237461800169),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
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

def factor21 : Polynomial := [((1),[7]),
    ((-237610350/1619057951),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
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

def factor22 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor22.eval phys := by
  norm_num [factor22,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor23 : Polynomial := [((86738641137/15500000000),[12]),
    ((-1),[]),
    ((-55738641137/15500000000),[4]),
    ((-1),[10])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor23.eval phys := by
  norm_num [factor23,IntervalCertificate.Polynomial.eval,physical]
  have hE := (hbox 3).1
  have hF := (hbox 4).1
  norm_num [initial,Box.lower,Box.upper,physical] at hE hF
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  have hm := mul_le_mul (sub_le_sub_left hE 1) (sub_le_sub_left hF 1)
    (sub_nonneg.mpr (hfc.trans_lt hc).le) (by norm_num)
  have hcap : sarea (f,1) (1,e) (X 2) ≤ (86738641137/15500000000)*(93/1000) := by
    nlinarith only [S.top_area_bound (S.free_open 2).mem,hm]
  nlinarith only [(S.weighted_top ht hcap).1]

def factor24 : Polynomial := [((488387461/25000000000),[1,5]),
    ((-17809637461/25000000000),[0,1]),
    ((13857/20000),[0,2])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor24.eval phys := by
  norm_num [factor24,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,2,5)) ≤ (17809637461/25000000000) := by
    let p : Polynomial := [((1),[2,5]),
    ((-1),[0,2])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (17809637461/25000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := LowerUpperPairSide.opposite_triangle_support S.domain hs 5 0 1 2 true [6] [6] []
    (149/20) (3) (1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor25 : Polynomial := [((-1048154582391/1000000000000),[1]),
    ((-802545417609/1000000000000),[0,1]),
    ((-1048154582391/1000000000000),[0,4]),
    ((18507/10000),[0,10]),
    ((18507/10000),[1,11])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor25.eval phys := by
  norm_num [factor25,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (0,4,8)) ≤ (802545417609/1000000000000) := by
    let p : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (802545417609/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := LowerUpperPairSide.opposite_triangle_support S.domain hs 4 0 1 8 true [6,
    9] [6,
    9] [6]
    (199/10) (694/93) (3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,4)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,4)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor26 : Polynomial := [((-109695417609/1000000000000),[4,7]),
    ((109695417609/1000000000000),[0,4]),
    ((109695417609/1000000000000),[6]),
    ((-802545417609/1000000000000),[0,6]),
    ((13857/20000),[0,10]),
    ((13857/20000),[6,11]),
    ((-13857/20000),[7,10])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor26.eval phys := by
  norm_num [factor26,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (0,4,8)) ≤ (802545417609/1000000000000) := by
    let p : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (802545417609/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := LowerUpperPairSide.opposite_triangle_support S.domain hs 4 0 6 8 true [9] [9] []
    (149/20) (3) (1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])
  have hy' : 0 ≤ sgArea false (Bracket.eval W (0,4,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,4,6)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor27 : Polynomial := [((85853/500000),[5,6]),
    ((-216139/250000),[0,6]),
    ((13857/20000),[0,10]),
    ((13857/20000),[6,11]),
    ((-13857/20000),[7,10])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor27.eval phys := by
  norm_num [factor27,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (0,5,8)) ≤ (216139/250000) := by
    let p : Polynomial := [((1),[5,10]),
    ((-1),[0,10])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (216139/250000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := LowerUpperPairSide.opposite_triangle_support S.domain hs 5 0 6 8 true [9] [9] []
    (149/20) (3) (1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])
  have hy' : 0 ≤ sgArea false (Bracket.eval W (0,5,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,5,6)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor28 : Polynomial := [((716421/1000000),[2,11]),
    ((1134279/1000000),[1,11]),
    ((-18507/10000),[2]),
    ((-18507/10000),[4,11]),
    ((18507/10000),[10])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor28.eval phys := by
  norm_num [factor28,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (1,2,4)) ≤ (716421/1000000) := by
    let p : Polynomial := [((1),[2]),
    ((-1),[1])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (716421/1000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := LowerUpperPairSide.opposite_triangle_support S.domain hs 1 2 8 4 true [6,
    9] [6,
    9] [9]
    (199/10) (694/93) (3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])
  have hy' : 0 ≤ sgArea true (Bracket.eval W (1,2,8)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,2,8)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor29 : Polynomial := [((666481594659/1000000000000),[11]),
    ((26368405341/1000000000000),[1,11]),
    ((-666481594659/1000000000000),[3,10]),
    ((-26368405341/1000000000000),[1,3]),
    ((-13857/20000),[13]),
    ((13857/20000),[3,12]),
    ((13857/20000),[10,13]),
    ((-13857/20000),[11,12])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor29.eval phys := by
  norm_num [factor29,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (1,3,9)) ≤ (666481594659/1000000000000) := by
    let p : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (666481594659/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := LowerUpperPairSide.opposite_triangle_support S.domain hs 1 3 8 9 true [6] [6] []
    (149/20) (3) (1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [triangleCost,σ]) (by norm_num [triangleCost,σ])
  have hy' : 0 ≤ sgArea true (Bracket.eval W (1,3,8)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,3,8)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor30 : Polynomial := [((-303707287593/500000000000),[2,3]),
    ((303707287593/500000000000),[1,3]),
    ((1023/1000),[2,7]),
    ((-1023/1000),[1,7])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor30.eval phys := by
  norm_num [factor30,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,6)) ≤ (207792712407/500000000000) := by
    let p : Polynomial := [((1),[7]),
    ((-1),[2,7]),
    ((-1),[3,6]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (207792712407/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 6) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (1,2,3)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,2,3)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor31 : Polynomial := [((-300032099853/1000000000000),[0,1]),
    ((-722967900147/1000000000000),[0,2]),
    ((1023/1000),[1,9]),
    ((1023/1000),[0,8])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor31.eval phys := by
  norm_num [factor31,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (1,2,7)) ≤ (300032099853/1000000000000) := by
    let p : Polynomial := [((1),[2,9]),
    ((-1),[1,9])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (300032099853/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 3) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,2)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,2)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor32 : Polynomial := [((35825255389/125000000000),[4,5]),
    ((92049744611/125000000000),[0,4]),
    ((-1023/1000),[1,5]),
    ((1023/1000),[1])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor32.eval phys := by
  norm_num [factor32,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,1,5)) ≤ (35825255389/125000000000) := by
    let p : Polynomial := [((1),[1,5]),
    ((-1),[0,1])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (35825255389/125000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,4,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,4,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor33 : Polynomial := [((370268532293/500000000000),[4,7]),
    ((141231467707/500000000000),[1,7]),
    ((-370268532293/500000000000),[6]),
    ((370268532293/500000000000),[1]),
    ((1023/1000),[5,6]),
    ((-1023/1000),[1,5])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor33.eval phys := by
  norm_num [factor33,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (4,5,6)) ≤ (141231467707/500000000000) := by
    let p : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (141231467707/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 6) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (1,4,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,4,6)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor34 : Polynomial := [((-41226447201/100000000000),[2]),
    ((41226447201/100000000000),[0,2]),
    ((61073552799/100000000000),[0,4]),
    ((-1023/1000),[0]),
    ((1023/1000),[]),
    ((-1023/1000),[3,4])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor34.eval phys := by
  norm_num [factor34,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,2,3)) ≤ (61073552799/100000000000) := by
    let p : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (61073552799/100000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 8) (d := 4) (e := 0) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,2,4)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,2,4)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor35 : Polynomial := [((-251284076589/500000000000),[11]),
    ((251284076589/500000000000),[2,11]),
    ((251284076589/500000000000),[3,10]),
    ((260215923411/500000000000),[2,3]),
    ((-1023/1000),[3,4]),
    ((1023/1000),[]),
    ((-1023/1000),[2])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor35.eval phys := by
  norm_num [factor35,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (3,4,8)) ≤ (260215923411/500000000000) := by
    let p : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (260215923411/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 0) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,3,8)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,8)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor36 : Polynomial := [((-30476177903/50000000000),[2,7]),
    ((30476177903/50000000000),[0,2]),
    ((20673822097/50000000000),[0,6]),
    ((-1023/1000),[0,8]),
    ((-1023/1000),[6,9]),
    ((1023/1000),[7,8])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor36.eval phys := by
  norm_num [factor36,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,2,7)) ≤ (20673822097/50000000000) := by
    let p : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (20673822097/50000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 3) (d := 6) (e := 0) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,2,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor37 : Polynomial := [((-98378834123/250000000000),[8,13]),
    ((98378834123/250000000000),[2,13]),
    ((98378834123/250000000000),[9,12]),
    ((157371165877/250000000000),[2,9]),
    ((1023/1000),[5,8]),
    ((-1023/1000),[2,5])]

theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor37.eval phys := by
  norm_num [factor37,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (5,7,9)) ≤ (157371165877/250000000000) := by
    let p : Polynomial := [((1),[8,13]),
    ((-1),[5,8]),
    ((-1),[9,12]),
    ((1),[5,12])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (157371165877/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 9) (b := 5) (c := 0) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,7,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,7,9)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor38 : Polynomial := [((-722967900147/1000000000000),[2,7]),
    ((-300032099853/1000000000000),[1,7]),
    ((1023/1000),[1,9]),
    ((-1023/1000),[6,9]),
    ((1023/1000),[7,8])]

theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor38.eval phys := by
  norm_num [factor38,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (1,2,7)) ≤ (300032099853/1000000000000) := by
    let p : Polynomial := [((1),[2,9]),
    ((-1),[1,9])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (300032099853/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 3) (d := 6) (e := 1) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (1,2,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,2,6)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor39 : Polynomial := [((-381236515989/1000000000000),[2,5]),
    ((-641763484011/1000000000000),[1,5]),
    ((1023/1000),[1,13]),
    ((1023/1000),[5,12])]

theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor39.eval phys := by
  norm_num [factor39,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (1,2,9)) ≤ (641763484011/1000000000000) := by
    let p : Polynomial := [((1),[2,13]),
    ((-1),[1,13])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (641763484011/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 4) (d := 5) (e := 1) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (1,2,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,2,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor40 : Polynomial := [((551459985513/1000000000000),[6,9]),
    ((-551459985513/1000000000000),[1,9]),
    ((-551459985513/1000000000000),[7,8]),
    ((-471540014487/1000000000000),[1,7]),
    ((1023/1000),[1,3]),
    ((-1023/1000),[3,6]),
    ((1023/1000),[7])]

theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor40.eval phys := by
  norm_num [factor40,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (1,3,7)) ≤ (471540014487/1000000000000) := by
    let p : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (471540014487/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 7) (b := 3) (c := 8) (d := 6) (e := 1) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (1,6,7)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,6,7)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor41 : Polynomial := [((102998997849/250000000000),[4,5]),
    ((152751002151/250000000000),[1,5]),
    ((-152751002151/250000000000),[1]),
    ((-1023/1000),[5,6]),
    ((-1023/1000),[4,7]),
    ((1023/1000),[6])]

theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor41.eval phys := by
  norm_num [factor41,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (1,5,6)) ≤ (102998997849/250000000000) := by
    let p : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (102998997849/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 1) (b := 6) (c := 9) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (1,4,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (1,4,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor42 : Polynomial := [((-519119676741/1000000000000),[4,5]),
    ((-503880323259/1000000000000),[3,4]),
    ((519119676741/1000000000000),[5]),
    ((503880323259/1000000000000),[]),
    ((-1023/1000),[2]),
    ((1023/1000),[2,3])]

theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor42.eval phys := by
  norm_num [factor42,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,4,5)) ≤ (503880323259/1000000000000) := by
    let p : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (503880323259/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (3,4,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,4,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor43 : Polynomial := [((-11064749823/20000000000),[5]),
    ((-9395250177/20000000000),[2,5]),
    ((-11064749823/20000000000),[2,3]),
    ((1023/1000),[2,13]),
    ((1023/1000),[5,12])]

theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor43.eval phys := by
  norm_num [factor43,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,9)) ≤ (9395250177/20000000000) := by
    let p : Polynomial := [((1),[13]),
    ((-1),[2,13]),
    ((-1),[3,12]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (9395250177/20000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 5) (e := 2) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor44 : Polynomial := [((130569/1000000),[4,11]),
    ((-130569/1000000),[3,4]),
    ((892431/1000000),[11]),
    ((-130569/1000000),[10]),
    ((130569/1000000),[]),
    ((-892431/1000000),[3,10]),
    ((-1023/1000),[2,11]),
    ((1023/1000),[2,3])]

theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor44.eval phys := by
  norm_num [factor44,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (2,4,8)) ≤ (892431/1000000) := by
    let p : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (892431/1000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (3,4,8)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,4,8)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor45 : Polynomial := [((-142438801413/250000000000),[9]),
    ((113311198587/250000000000),[5,8]),
    ((-113311198587/250000000000),[5]),
    ((142438801413/250000000000),[3,8]),
    ((1023/1000),[7]),
    ((-1023/1000),[3,6]),
    ((1023/1000),[6,9]),
    ((-1023/1000),[7,8])]

theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor45.eval phys := by
  norm_num [factor45,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (3,5,6)) ≤ (142438801413/250000000000) := by
    let p : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (142438801413/250000000000)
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

def factor46 : Polynomial := [((99900853567/100000000000),[11]),
    ((-2399146433/100000000000),[5,10]),
    ((2399146433/100000000000),[5]),
    ((-99900853567/100000000000),[3,10]),
    ((-1023/1000),[2,11]),
    ((1023/1000),[2,3])]

theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor46.eval phys := by
  norm_num [factor46,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (2,5,8)) ≤ (99900853567/100000000000) := by
    let p : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (99900853567/100000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (3,5,8)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,5,8)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor47 : Polynomial := [((8728954653/20000000000),[6,11]),
    ((-8728954653/20000000000),[3,6]),
    ((11731045347/20000000000),[11]),
    ((-8728954653/20000000000),[7,10]),
    ((8728954653/20000000000),[7]),
    ((-11731045347/20000000000),[3,10]),
    ((-1023/1000),[2,11]),
    ((1023/1000),[2,3])]

theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor47.eval phys := by
  norm_num [factor47,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (2,6,8)) ≤ (11731045347/20000000000) := by
    let p : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (11731045347/20000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 6) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (3,6,8)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,6,8)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor48 : Polynomial := [((-141231467707/500000000000),[4,9]),
    ((370268532293/500000000000),[5,8]),
    ((-370268532293/500000000000),[4,5]),
    ((141231467707/500000000000),[8]),
    ((1023/1000),[4,7]),
    ((-1023/1000),[6]),
    ((1023/1000),[6,9]),
    ((-1023/1000),[7,8])]

theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor48.eval phys := by
  norm_num [factor48,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (4,5,6)) ≤ (141231467707/500000000000) := by
    let p : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (141231467707/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (4,5,7)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (4,5,7)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor49 : Polynomial := [((242981751887/500000000000),[8,13]),
    ((268518248113/500000000000),[5,8]),
    ((-242981751887/500000000000),[9,12]),
    ((-268518248113/500000000000),[5,12]),
    ((-1023/1000),[6,13]),
    ((1023/1000),[7,12]),
    ((1023/1000),[6,9]),
    ((-1023/1000),[7,8])]

theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor49.eval phys := by
  norm_num [factor49,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (5,6,9)) ≤ (242981751887/500000000000) := by
    let p : Polynomial := [((1),[6,13]),
    ((-1),[5,6]),
    ((-1),[7,12]),
    ((1),[5,12])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (242981751887/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (5,7,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (5,7,9)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor50 : Polynomial := [((320583650433/500000000000),[7]),
    ((-190916349567/500000000000),[5,6]),
    ((-320583650433/500000000000),[5]),
    ((-320583650433/500000000000),[3,6]),
    ((1023/1000),[6,13]),
    ((-1023/1000),[7,12]),
    ((1023/1000),[5,12])]

theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor50.eval phys := by
  norm_num [factor50,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (3,6,9)) ≤ (190916349567/500000000000) := by
    let p : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (190916349567/500000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 5) (e := 6) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (3,5,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,5,6)) (sg := true) (by decide +kernel))]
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
    factor45,
    factor46,
    factor47,
    factor48,
    factor49,
    factor50]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor46_nonneg S ht hbox hs,
    factor47_nonneg S ht hbox hs,
    factor48_nonneg S ht hbox hs,
    factor49_nonneg S ht hbox hs,
    factor50_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩


def final : Box := initial

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage53Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds final phys := by
  have hs := Context16.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven

  exact h0

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage54Coordinates
