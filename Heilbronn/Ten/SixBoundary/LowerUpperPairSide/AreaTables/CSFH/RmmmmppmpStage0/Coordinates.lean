module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AxisDirections

/-! The coordinate refinements following CS_FH/rmmmmppmp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[2, 3]), ((-1),[0, 2]), ((1),[0]), ((-72519/100000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(72519/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-62903/200000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(62903/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-151413/500000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(151413/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2]), ((-333077/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(333077/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((625633/1000000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(374367/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-372979/1000000),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(627021/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-116849/1000000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(116849/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-223009/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(223009/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11]), ((-29141/100000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(29141/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-336461/1000000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(336461/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8]), ((-397777/1000000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(397777/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-169123/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(169123/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[8, 13]), ((-1),[1, 13]), ((-1),[9, 12]), ((1),[1, 9]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor19 : Polynomial := [((173/25000),[10]), ((-173/25000),[8]), ((1),[11]), ((-1),[9]), ((-99207/500000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hcross := crossing_of_signs hs (u := 2) (v := 5) (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
  have harea0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea0
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at harea0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea0
  have harea1 := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(52707/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea1
  rw [← signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)] at harea1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea1
  have hprojx : projectedGap (hull a h b c e f X) 2 5 .x false (0) := S.projection_order (by decide +kernel)
  have hdirx := S.axis_gap hcross .x (by norm_num) hprojx
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdirx
  have hsignx : ((X 2).1-(X 1).1) ≤ 0 := by linarith only [hdirx]
  have hboundx00 : (607571/1000000) ≤ h := (by have hh := (hbox 5).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hboundx01 : (X 3).2 ≤ (600651/1000000) := (by have hh := (hbox 13).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hlowerx : (173/25000) ≤ (h-(X 3).2) := by linarith only [hboundx00, hboundx01]
  have htx := mul_le_mul_of_nonpos_right hlowerx hsignx
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  obtain ⟨hj,hk,_⟩ := S.right_location
  obtain ⟨hx,hx1,hy,hy1⟩ := S.free_open 3
  have hSide := (S.side_gaps (by have hh := (hbox 1).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) (by have hh := (hbox 2).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).2.2.1
  have hprojy : projectedGap (hull a h b c e f X) 2 5 .y true (93000/535729) := by
    norm_num [projectedGap,Axis.coordinate,hull,hullLabel,cloud,max_def,min_def]
    split_ifs <;> linarith only [ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc,hj,hk,hx,hx1,hy,hy1,hSide]
  have hdiry := S.axis_gap hcross .y (by norm_num) hprojy
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdiry
  have hsigny : 0 ≤ ((X 2).2-(X 1).2) := by linarith only [hdiry,mul_nonneg (by norm_num : (0:ℝ) ≤ (93000/535729)) (abs_nonneg ((X 2).1-(X 1).1))]
  have hboundy10 : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have huppery : ((X 3).1-0) ≤ (1) := by linarith only [hboundy10]
  have hty := mul_le_mul_of_nonneg_right huppery hsigny
  norm_num [IntervalCertificate.Polynomial.eval,physical] at htx hty ⊢
  nlinarith only [harea0,harea1,htx,hty]

def factor20 : Polynomial := [((1),[0]), ((-66727/500000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (119863/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (21139/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (881577/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (413619/500000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (119863/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (607571/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(151413/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (151413/500000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (93/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr5' : (390299/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (387941/500000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr2' : c ≤ (205003/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (205003/250000) := hfc.trans hr2'
  have hr0' : (65097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (714317/1000000)) (by norm_num)
    (by linarith only [hr2',hr1]) ha.le hABC)
  have hr5'' : (423937/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (714317/1000000)) (by norm_num)
    (by linarith only [hr2',hr1]) hk hBCS)
  have hr1' : (2673/25000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (434903/500000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (807479/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (807479/1000000) := hfc.trans hr2''
  have hr0'' : (132751/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (700559/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1']) ha.le hABC)
  have hr5''' : (432263/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (700559/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1']) hk hBCS)
  have hr1'' : (21447/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867249/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (804103/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (804103/1000000) := hfc.trans hr2'''
  have hr0''' : (66727/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (174217/250000)) (by norm_num)
    (by linarith only [hr2''',hr1'']) ha.le hABC)
  have hr5'''' : (54319/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (174217/250000)) (by norm_num)
    (by linarith only [hr2''',hr1'']) hk hBCS)
  have hr1''' : (53661/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433273/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (803153/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (803153/1000000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0''']

def factor21 : Polynomial := [((1),[1]), ((-53661/500000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (119863/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (21139/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (881577/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (413619/500000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (119863/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (607571/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(151413/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (151413/500000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (93/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr5' : (390299/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (387941/500000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr2' : c ≤ (205003/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (205003/250000) := hfc.trans hr2'
  have hr0' : (65097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (714317/1000000)) (by norm_num)
    (by linarith only [hr2',hr1]) ha.le hABC)
  have hr5'' : (423937/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (714317/1000000)) (by norm_num)
    (by linarith only [hr2',hr1]) hk hBCS)
  have hr1' : (2673/25000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (434903/500000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (807479/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (807479/1000000) := hfc.trans hr2''
  have hr0'' : (132751/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (700559/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1']) ha.le hABC)
  have hr5''' : (432263/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (700559/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1']) hk hBCS)
  have hr1'' : (21447/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867249/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (804103/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (804103/1000000) := hfc.trans hr2'''
  have hr0''' : (66727/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (174217/250000)) (by norm_num)
    (by linarith only [hr2''',hr1'']) ha.le hABC)
  have hr5'''' : (54319/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (174217/250000)) (by norm_num)
    (by linarith only [hr2''',hr1'']) hk hBCS)
  have hr1''' : (53661/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433273/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (803153/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (803153/1000000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1''']

def factor22 : Polynomial := [((-1),[2]), ((803153/1000000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (119863/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (21139/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (881577/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (413619/500000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (119863/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (607571/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(151413/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (151413/500000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (93/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr5' : (390299/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (387941/500000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr2' : c ≤ (205003/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (205003/250000) := hfc.trans hr2'
  have hr0' : (65097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (714317/1000000)) (by norm_num)
    (by linarith only [hr2',hr1]) ha.le hABC)
  have hr5'' : (423937/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (714317/1000000)) (by norm_num)
    (by linarith only [hr2',hr1]) hk hBCS)
  have hr1' : (2673/25000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (434903/500000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (807479/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (807479/1000000) := hfc.trans hr2''
  have hr0'' : (132751/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (700559/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1']) ha.le hABC)
  have hr5''' : (432263/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (700559/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1']) hk hBCS)
  have hr1'' : (21447/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867249/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (804103/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (804103/1000000) := hfc.trans hr2'''
  have hr0''' : (66727/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (174217/250000)) (by norm_num)
    (by linarith only [hr2''',hr1'']) ha.le hABC)
  have hr5'''' : (54319/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (174217/250000)) (by norm_num)
    (by linarith only [hr2''',hr1'']) hk hBCS)
  have hr1''' : (53661/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433273/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (803153/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (803153/1000000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr2'''']

def factor23 : Polynomial := [((1),[13]), ((-54319/125000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (119863/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (21139/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (881577/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (413619/500000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (119863/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (607571/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(151413/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (151413/500000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (93/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr5' : (390299/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (387941/500000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr2' : c ≤ (205003/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (205003/250000) := hfc.trans hr2'
  have hr0' : (65097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (714317/1000000)) (by norm_num)
    (by linarith only [hr2',hr1]) ha.le hABC)
  have hr5'' : (423937/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (714317/1000000)) (by norm_num)
    (by linarith only [hr2',hr1]) hk hBCS)
  have hr1' : (2673/25000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (434903/500000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (807479/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (807479/1000000) := hfc.trans hr2''
  have hr0'' : (132751/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (700559/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1']) ha.le hABC)
  have hr5''' : (432263/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (700559/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1']) hk hBCS)
  have hr1'' : (21447/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867249/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (804103/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (804103/1000000) := hfc.trans hr2'''
  have hr0''' : (66727/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (174217/250000)) (by norm_num)
    (by linarith only [hr2''',hr1'']) ha.le hABC)
  have hr5'''' : (54319/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (174217/250000)) (by norm_num)
    (by linarith only [hr2''',hr1'']) hk hBCS)
  have hr1''' : (53661/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433273/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (803153/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (803153/1000000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr5'''']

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

def factor25 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((22949/62500),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),false,(22949/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]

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
   factor27_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,3,true,(10543/15625)⟩, ⟨1,13,false,(118497/200000)⟩,
   ⟨2,1,false,(185233/500000)⟩, ⟨2,2,true,(308403/500000)⟩,
   ⟨2,13,true,(390299/1000000)⟩, ⟨3,2,false,(205003/250000)⟩,
   ⟨3,12,true,(884237/1000000)⟩, ⟨4,4,false,(745213/1000000)⟩]

def state0 : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(185233/500000)), ((308403/500000),(205003/250000)), ((10543/15625),(907/1000)), ((21139/200000),(745213/1000000)), ((607571/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((206271/500000),(855381/1000000)), ((4809/40000),(292319/500000)), ((39739/200000),(337849/500000)), ((304799/1000000),(384607/500000)), ((884237/1000000),(1)), ((390299/1000000),(118497/200000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,4,false,(9842/15625)⟩, ⟨6,4,true,(157497/1000000)⟩,
   ⟨7,9,true,(163581/1000000)⟩, ⟨8,8,false,(205003/250000)⟩,
   ⟨9,11,true,(156099/500000)⟩, ⟨10,10,false,(125077/200000)⟩,
   ⟨11,10,false,(601697/1000000)⟩, ⟨12,9,false,(484367/1000000)⟩]

def state1 : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(185233/500000)), ((308403/500000),(205003/250000)), ((10543/15625),(907/1000)), ((157497/1000000),(9842/15625)), ((607571/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((206271/500000),(205003/250000)), ((163581/1000000),(484367/1000000)), ((39739/200000),(601697/1000000)), ((156099/500000),(384607/500000)), ((884237/1000000),(1)), ((390299/1000000),(118497/200000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,11,false,(151799/200000)⟩, ⟨14,8,true,(9069/20000)⟩,
   ⟨15,8,true,(487331/1000000)⟩, ⟨16,10,true,(214867/1000000)⟩,
   ⟨17,9,false,(84831/200000)⟩, ⟨18,5,true,(10543/15625)⟩,
   ⟨19,11,true,(361203/1000000)⟩, ⟨20,0,true,(66727/500000)⟩]

def state2 : Box := [((66727/500000),(7689/10000)), ((21139/200000),(185233/500000)), ((308403/500000),(205003/250000)), ((10543/15625),(907/1000)), ((157497/1000000),(9842/15625)), ((10543/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((487331/1000000),(205003/250000)), ((163581/1000000),(84831/200000)), ((214867/1000000),(601697/1000000)), ((361203/1000000),(151799/200000)), ((884237/1000000),(1)), ((390299/1000000),(118497/200000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨21,1,true,(53661/500000)⟩, ⟨22,2,false,(803153/1000000)⟩,
   ⟨23,13,true,(54319/125000)⟩, ⟨24,0,true,(133653/1000000)⟩,
   ⟨25,0,false,(149793/200000)⟩, ⟨25,1,true,(107347/1000000)⟩,
   ⟨0,3,true,(710419/1000000)⟩, ⟨1,3,true,(749067/1000000)⟩]

def state3 : Box := [((133653/1000000),(149793/200000)), ((107347/1000000),(185233/500000)), ((308403/500000),(803153/1000000)), ((749067/1000000),(907/1000)), ((157497/1000000),(9842/15625)), ((10543/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((487331/1000000),(205003/250000)), ((163581/1000000),(84831/200000)), ((214867/1000000),(601697/1000000)), ((361203/1000000),(151799/200000)), ((884237/1000000),(1)), ((54319/125000),(118497/200000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨2,1,false,(146021/500000)⟩, ⟨2,2,true,(309229/500000)⟩,
   ⟨2,13,true,(27201/62500)⟩, ⟨3,2,false,(200719/250000)⟩,
   ⟨3,12,true,(904073/1000000)⟩, ⟨5,4,false,(628037/1000000)⟩,
   ⟨6,4,true,(114483/500000)⟩, ⟨7,9,true,(21/125)⟩]

def state4 : Box := [((133653/1000000),(149793/200000)), ((107347/1000000),(146021/500000)), ((309229/500000),(200719/250000)), ((749067/1000000),(907/1000)), ((114483/500000),(628037/1000000)), ((10543/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((487331/1000000),(205003/250000)), ((21/125),(84831/200000)), ((214867/1000000),(601697/1000000)), ((361203/1000000),(151799/200000)), ((904073/1000000),(1)), ((27201/62500),(118497/200000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨26,8,false,(78703/100000)⟩, ⟨11,10,false,(596873/1000000)⟩,
   ⟨13,11,false,(187573/250000)⟩, ⟨15,8,true,(546253/1000000)⟩,
   ⟨16,10,true,(61069/250000)⟩, ⟨17,9,false,(388719/1000000)⟩,
   ⟨18,5,true,(749067/1000000)⟩, ⟨19,11,true,(366063/1000000)⟩]

def state5 : Box := [((133653/1000000),(149793/200000)), ((107347/1000000),(146021/500000)), ((309229/500000),(200719/250000)), ((749067/1000000),(907/1000)), ((114483/500000),(628037/1000000)), ((749067/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((546253/1000000),(78703/100000)), ((21/125),(388719/1000000)), ((61069/250000),(596873/1000000)), ((366063/1000000),(187573/250000)), ((904073/1000000),(1)), ((27201/62500),(118497/200000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨24,0,true,(133711/1000000)⟩, ⟨25,0,false,(681553/1000000)⟩,
   ⟨1,3,true,(749731/1000000)⟩, ⟨2,1,false,(58353/200000)⟩,
   ⟨2,13,true,(435389/1000000)⟩, ⟨3,2,false,(200701/250000)⟩,
   ⟨3,12,true,(452073/500000)⟩, ⟨6,4,true,(114749/500000)⟩]

def state6 : Box := [((133711/1000000),(681553/1000000)), ((107347/1000000),(58353/200000)), ((309229/500000),(200701/250000)), ((749731/1000000),(907/1000)), ((114749/500000),(628037/1000000)), ((749067/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((546253/1000000),(78703/100000)), ((21/125),(388719/1000000)), ((61069/250000),(596873/1000000)), ((366063/1000000),(187573/250000)), ((452073/500000),(1)), ((435389/1000000),(118497/200000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨7,9,true,(168017/1000000)⟩, ⟨26,8,false,(155043/200000)⟩,
   ⟨11,10,false,(594969/1000000)⟩, ⟨13,11,false,(722687/1000000)⟩,
   ⟨15,8,true,(560261/1000000)⟩, ⟨16,10,true,(245061/1000000)⟩,
   ⟨17,9,false,(189949/500000)⟩, ⟨27,11,true,(76409/200000)⟩]

def state7 : Box := [((133711/1000000),(681553/1000000)), ((107347/1000000),(58353/200000)), ((309229/500000),(200701/250000)), ((749731/1000000),(907/1000)), ((114749/500000),(628037/1000000)), ((749067/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((560261/1000000),(155043/200000)), ((168017/1000000),(189949/500000)), ((245061/1000000),(594969/1000000)), ((76409/200000),(722687/1000000)), ((452073/500000),(1)), ((435389/1000000),(118497/200000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨18,5,true,(749731/1000000)⟩]

def state8 : Box := [((133711/1000000),(681553/1000000)), ((107347/1000000),(58353/200000)), ((309229/500000),(200701/250000)), ((749731/1000000),(907/1000)), ((114749/500000),(628037/1000000)), ((749731/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((560261/1000000),(155043/200000)), ((168017/1000000),(189949/500000)), ((245061/1000000),(594969/1000000)), ((76409/200000),(722687/1000000)), ((452073/500000),(1)), ((435389/1000000),(118497/200000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state8.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  have h7 := refineBox_sound h6 hf cuts7_checked
  exact refineBox_sound h7 hf cuts8_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmpStage0.Coordinates
