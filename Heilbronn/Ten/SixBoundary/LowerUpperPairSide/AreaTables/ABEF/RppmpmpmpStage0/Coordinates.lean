module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpmpStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AxisDirections

/-! The coordinate refinements following AB_EF/rppmpmpmp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpmpStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-90827/250000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(90827/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-11107/50000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(11107/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((300397/1000000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(699603/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[5]), ((-1),[0]), ((-328079/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(328079/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((133531/200000),[]), ((1),[3, 12])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(66469/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((167731/250000),[]), ((1),[3, 8])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(82269/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8]), ((-8703/62500),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(8703/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-58457/500000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(58457/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-95261/1000000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(95261/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor17 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[4, 5]), ((-1),[1, 5]), ((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-449/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hc := S.domain.quad_checked hs (q := (1,8,4,5)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor19 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((551/1000),[]), ((-1),[9]), ((-1),[5, 8]), ((1),[3, 8])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hc := S.domain.quad_checked hs (q := (3,4,5,7)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor20 : Polynomial := [((1),[3, 12]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := S.ear_bounds.right_box_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[12]), ((-71/100),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := S.right_abscissa
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-122931/1000000),[10]), ((122931/1000000),[8]), ((1),[11]), ((-1),[9]), ((-218693/1000000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hcross := crossing_of_signs hs (u := 0) (v := 4) (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
  have harea0 := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea0
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at harea0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea0
  have harea1 := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(125693/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea1
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at harea1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea1
  have hprojx : projectedGap (hull a h b c e f X) 0 4 .x true (0) := S.projection_order (by decide +kernel)
  have hdirx := S.axis_gap hcross .x (by norm_num) hprojx
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdirx
  have hsignx : 0 ≤ ((X 2).1-(X 1).1) := by linarith only [hdirx]
  have hboundx10 : a ≤ (73253/250000) := (by have hh := (hbox 0).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hboundx11 : (415943/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hupperx : (a-e) ≤ (-122931/1000000) := by linarith only [hboundx10, hboundx11]
  have htx := mul_le_mul_of_nonneg_right hupperx hsignx
  have hay0 : a ≤ (73253/250000) := (by have hh := (hbox 0).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hay2 : (415943/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hprojy : projectedGap (hull a h b c e f X) 0 4 .y true (122931/1000000) := by
    norm_num [projectedGap,Axis.coordinate,hull,hullLabel,cloud,max_def,min_def]
    split_ifs <;> linarith only [hay0,hay2]
  have hdiry := S.axis_gap hcross .y (by norm_num) hprojy
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdiry
  have hsigny : 0 ≤ ((X 2).2-(X 1).2) := by linarith only [hdiry,mul_nonneg (by norm_num : (0:ℝ) ≤ (122931/1000000)) (abs_nonneg ((X 2).1-(X 1).1))]
  have huppery : ((1-0) : ℝ) ≤ (1) := by norm_num
  have hty := mul_le_mul_of_nonneg_right huppery hsigny
  norm_num [IntervalCertificate.Polynomial.eval,physical] at htx hty ⊢
  nlinarith only [harea0,harea1,htx,hty]

def factor23 : Polynomial := [((-165031/250000),[4, 11]), ((2971077/3125000),[5, 10]), ((-2971077/3125000),[4, 5]), ((165031/250000),[10]), ((-10067929/6250000),[2]), ((10067929/6250000),[2, 11])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 5) (b := 2)
        (c := 9) (d := 8) (e := 4) (by decide +kernel)
      have he0 := exported_hold S hbox hs (⟨areaIndex (2,5,9),true,(166103/500000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((5763/10000) : ℝ)^2 ≤ sarea (W 5) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := exported_hold S hbox hs (⟨areaIndex (2,8,9),true,(150617/1000000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((97/250) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := exported_hold S hbox hs (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((3049/10000) : ℝ)^2 ≤ sarea (W 9) (W 8) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (5763/10000)) (v := (97/250))
        (w := (3049/10000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  have hb := exported_hold S hbox hs (⟨areaIndex (2,4,5),false,(165031/250000)⟩ : Endpoint)
    (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  have hp : 0 ≤ sgArea true (Bracket.eval W (4,5,8)) := by
    rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)]
    exact (S.domain.area_vars (areaIndex (4,5,8))).1
  have hm := mul_le_mul_of_nonneg_right hb hp
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc hm ⊢
  nlinarith only [hc,hm]

def factor24 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((721/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-36591/250000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(36591/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[8, 11]), ((-1),[8]), ((-1),[4, 11]), ((-1),[9, 10]), ((1),[4, 9]), ((1),[10]), ((-49879/500000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(49879/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-311693/1000000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(311693/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor30 : Polynomial := [((1),[2, 5]), ((-1),[1, 5]), ((-1),[2, 3]), ((1),[1, 3])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hc := S.contact_orders.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor31 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-93/1000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((907/1000),[]), ((1),[3, 10])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]

theorem factors_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S hbox hs,
   factor1_nonneg S hbox hs,
   factor2_nonneg S hbox hs,
   factor3_nonneg S hbox hs,
   factor4_nonneg S hbox hs,
   factor5_nonneg S hbox hs,
   factor6_nonneg S hbox hs,
   factor7_nonneg S hbox hs,
   factor8_nonneg S hbox hs,
   factor9_nonneg S hbox hs,
   factor10_nonneg S hbox hs,
   factor11_nonneg S hbox hs,
   factor12_nonneg S hbox hs,
   factor13_nonneg S hbox hs,
   factor14_nonneg S hbox hs,
   factor15_nonneg S hbox hs,
   factor16_nonneg S hbox hs,
   factor17_nonneg S hbox hs,
   factor18_nonneg S hbox hs,
   factor19_nonneg S hbox hs,
   factor20_nonneg S hbox hs,
   factor21_nonneg S hbox hs,
   factor22_nonneg S hbox hs,
   factor23_nonneg S hbox hs,
   factor24_nonneg S hbox hs,
   factor25_nonneg S hbox hs,
   factor26_nonneg S hbox hs,
   factor27_nonneg S hbox hs,
   factor28_nonneg S hbox hs,
   factor29_nonneg S hbox hs,
   factor30_nonneg S hbox hs,
   factor31_nonneg S hbox hs,
   factor32_nonneg S hbox hs,
   factor33_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,1,true,(2533/10000)⟩, ⟨1,13,false,(34243/50000)⟩,
   ⟨2,0,false,(286747/1000000)⟩, ⟨2,4,false,(76227/125000)⟩,
   ⟨3,5,true,(44789/100000)⟩, ⟨4,13,true,(29591/200000)⟩,
   ⟨5,2,false,(438739/500000)⟩, ⟨5,12,true,(309851/500000)⟩]

def state0 : Box := [((119811/1000000),(286747/1000000)), ((2533/10000),(282237/500000)), ((105763/250000),(438739/500000)), ((415943/1000000),(907/1000)), ((105659/1000000),(76227/125000)), ((44789/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((77917/500000),(723317/1000000)), ((129479/500000),(170863/200000)), ((14261/62500),(907/1000)), ((508943/1000000),(907/1000)), ((309851/500000),(1)), ((29591/200000),(34243/50000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,4,false,(608749/1000000)⟩, ⟨6,13,false,(287469/500000)⟩,
   ⟨7,9,false,(417511/500000)⟩, ⟨8,8,true,(21439/125000)⟩,
   ⟨9,9,true,(263601/1000000)⟩, ⟨10,8,false,(689727/1000000)⟩,
   ⟨11,10,true,(230437/1000000)⟩, ⟨12,11,true,(255957/500000)⟩]

def state1 : Box := [((119811/1000000),(286747/1000000)), ((2533/10000),(282237/500000)), ((105763/250000),(438739/500000)), ((415943/1000000),(907/1000)), ((105659/1000000),(608749/1000000)), ((44789/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21439/125000),(689727/1000000)), ((263601/1000000),(417511/500000)), ((230437/1000000),(907/1000)), ((255957/500000),(907/1000)), ((309851/500000),(1)), ((29591/200000),(287469/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,8,false,(101689/200000)⟩, ⟨14,10,true,(54183/200000)⟩,
   ⟨15,9,false,(834097/1000000)⟩, ⟨16,4,true,(2533/10000)⟩,
   ⟨17,3,true,(31137/62500)⟩, ⟨18,10,true,(27551/100000)⟩,
   ⟨19,9,false,(77041/100000)⟩, ⟨20,12,true,(663443/1000000)⟩]

def state2 : Box := [((119811/1000000),(286747/1000000)), ((2533/10000),(282237/500000)), ((105763/250000),(438739/500000)), ((31137/62500),(907/1000)), ((2533/10000),(608749/1000000)), ((44789/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21439/125000),(101689/200000)), ((263601/1000000),(77041/100000)), ((27551/100000),(907/1000)), ((255957/500000),(907/1000)), ((663443/1000000),(1)), ((29591/200000),(287469/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨21,12,true,(71/100)⟩, ⟨22,9,false,(358471/500000)⟩,
   ⟨23,10,true,(28299/100000)⟩, ⟨24,0,true,(29799/200000)⟩,
   ⟨24,1,false,(553151/1000000)⟩, ⟨24,2,true,(577627/1000000)⟩,
   ⟨0,1,true,(132317/500000)⟩, ⟨2,0,false,(2333/10000)⟩]

def state3 : Box := [((29799/200000),(2333/10000)), ((132317/500000),(553151/1000000)), ((577627/1000000),(438739/500000)), ((31137/62500),(907/1000)), ((2533/10000),(608749/1000000)), ((44789/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21439/125000),(101689/200000)), ((263601/1000000),(358471/500000)), ((28299/100000),(907/1000)), ((255957/500000),(907/1000)), ((71/100),(1)), ((29591/200000),(287469/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨2,3,false,(373357/500000)⟩, ⟨2,4,false,(108393/250000)⟩,
   ⟨3,5,true,(238537/500000)⟩, ⟨4,13,true,(151751/1000000)⟩,
   ⟨5,2,false,(105461/125000)⟩, ⟨5,12,true,(788009/1000000)⟩,
   ⟨5,13,false,(52653/100000)⟩, ⟨6,13,false,(186769/500000)⟩]

def state4 : Box := [((29799/200000),(2333/10000)), ((132317/500000),(553151/1000000)), ((577627/1000000),(105461/125000)), ((31137/62500),(373357/500000)), ((2533/10000),(108393/250000)), ((238537/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21439/125000),(101689/200000)), ((263601/1000000),(358471/500000)), ((28299/100000),(907/1000)), ((255957/500000),(907/1000)), ((788009/1000000),(1)), ((151751/1000000),(186769/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨25,5,false,(891549/1000000)⟩, ⟨7,9,false,(651197/1000000)⟩,
   ⟨26,10,false,(206919/250000)⟩, ⟨27,10,true,(167279/500000)⟩,
   ⟨8,8,true,(19163/100000)⟩, ⟨9,9,true,(308911/1000000)⟩,
   ⟨11,10,true,(378723/1000000)⟩, ⟨12,11,true,(578071/1000000)⟩]

def state5 : Box := [((29799/200000),(2333/10000)), ((132317/500000),(553151/1000000)), ((577627/1000000),(105461/125000)), ((31137/62500),(373357/500000)), ((2533/10000),(108393/250000)), ((238537/500000),(891549/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19163/100000),(101689/200000)), ((308911/1000000),(651197/1000000)), ((378723/1000000),(206919/250000)), ((578071/1000000),(907/1000)), ((788009/1000000),(1)), ((151751/1000000),(186769/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨13,8,false,(105803/250000)⟩, ⟨14,10,true,(421561/1000000)⟩,
   ⟨28,11,true,(121579/200000)⟩, ⟨29,5,true,(31137/62500)⟩,
   ⟨16,1,false,(108393/250000)⟩, ⟨16,4,true,(132317/500000)⟩,
   ⟨17,3,true,(50587/100000)⟩, ⟨19,9,false,(80539/125000)⟩]

def state6 : Box := [((29799/200000),(2333/10000)), ((132317/500000),(108393/250000)), ((577627/1000000),(105461/125000)), ((50587/100000),(373357/500000)), ((132317/500000),(108393/250000)), ((31137/62500),(891549/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19163/100000),(105803/250000)), ((308911/1000000),(80539/125000)), ((421561/1000000),(206919/250000)), ((121579/200000),(907/1000)), ((788009/1000000),(1)), ((151751/1000000),(186769/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨30,5,true,(50587/100000)⟩, ⟨24,0,true,(80303/500000)⟩,
   ⟨24,2,true,(331631/500000)⟩, ⟨0,1,true,(341927/1000000)⟩,
   ⟨2,0,false,(45291/200000)⟩, ⟨2,3,false,(688849/1000000)⟩,
   ⟨2,4,false,(202441/500000)⟩, ⟨4,13,true,(185347/1000000)⟩]

def state7 : Box := [((80303/500000),(45291/200000)), ((341927/1000000),(108393/250000)), ((331631/500000),(105461/125000)), ((50587/100000),(688849/1000000)), ((132317/500000),(202441/500000)), ((50587/100000),(891549/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19163/100000),(105803/250000)), ((308911/1000000),(80539/125000)), ((421561/1000000),(206919/250000)), ((121579/200000),(907/1000)), ((788009/1000000),(1)), ((185347/1000000),(186769/500000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨5,2,false,(407647/500000)⟩, ⟨5,12,true,(7111/8000)⟩,
   ⟨6,3,true,(143181/250000)⟩, ⟨6,13,false,(70981/250000)⟩,
   ⟨25,5,false,(410939/500000)⟩, ⟨7,9,false,(600149/1000000)⟩,
   ⟨31,9,true,(161651/500000)⟩, ⟨26,10,false,(151491/200000)⟩]

def state8 : Box := [((80303/500000),(45291/200000)), ((341927/1000000),(108393/250000)), ((331631/500000),(407647/500000)), ((143181/250000),(688849/1000000)), ((132317/500000),(202441/500000)), ((50587/100000),(410939/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19163/100000),(105803/250000)), ((161651/500000),(600149/1000000)), ((421561/1000000),(151491/200000)), ((121579/200000),(907/1000)), ((7111/8000),(1)), ((185347/1000000),(70981/250000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨32,11,false,(835009/1000000)⟩, ⟨33,8,true,(219909/1000000)⟩,
   ⟨9,9,true,(172117/500000)⟩, ⟨11,10,true,(85133/200000)⟩,
   ⟨12,11,true,(627327/1000000)⟩, ⟨13,8,false,(41337/125000)⟩,
   ⟨14,10,true,(25261/50000)⟩, ⟨28,11,true,(680509/1000000)⟩]

def state9 : Box := [((80303/500000),(45291/200000)), ((341927/1000000),(108393/250000)), ((331631/500000),(407647/500000)), ((143181/250000),(688849/1000000)), ((132317/500000),(202441/500000)), ((50587/100000),(410939/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((219909/1000000),(41337/125000)), ((172117/500000),(600149/1000000)), ((25261/50000),(151491/200000)), ((680509/1000000),(835009/1000000)), ((7111/8000),(1)), ((185347/1000000),(70981/250000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨29,5,true,(143181/250000)⟩, ⟨16,1,false,(202441/500000)⟩,
   ⟨16,4,true,(341927/1000000)⟩, ⟨19,9,false,(597087/1000000)⟩,
   ⟨22,9,false,(297431/500000)⟩]

def state10 : Box := [((80303/500000),(45291/200000)), ((341927/1000000),(202441/500000)), ((331631/500000),(407647/500000)), ((143181/250000),(688849/1000000)), ((341927/1000000),(202441/500000)), ((143181/250000),(410939/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((219909/1000000),(41337/125000)), ((172117/500000),(297431/500000)), ((25261/50000),(151491/200000)), ((680509/1000000),(835009/1000000)), ((7111/8000),(1)), ((185347/1000000),(70981/250000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state10.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  have h7 := refineBox_sound h6 hf cuts7_checked
  have h8 := refineBox_sound h7 hf cuts8_checked
  have h9 := refineBox_sound h8 hf cuts9_checked
  exact refineBox_sound h9 hf cuts10_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmpmpStage0.Coordinates
