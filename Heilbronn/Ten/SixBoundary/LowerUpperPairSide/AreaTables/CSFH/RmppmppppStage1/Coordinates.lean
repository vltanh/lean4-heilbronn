module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AxisDirections

/-! The coordinate refinements following CS_FH/rmppmpppp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-299463/1000000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(299463/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((-347/500),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(153/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-4541/40000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(4541/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-128571/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(128571/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-256403/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(256403/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10]), ((-256317/1000000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),true,(256317/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-179499/1000000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(179499/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[8, 13]), ((-1),[1, 13]), ((-1),[9, 12]), ((1),[1, 9]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-369741/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(369741/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor12 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor13 : Polynomial := [((-26887/1000000),[10]), ((26887/1000000),[8]), ((1),[11]), ((-1),[9]), ((-119127/500000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hcross := crossing_of_signs hs (u := 2) (v := 5) (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
  have harea0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea0
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at harea0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea0
  have harea1 := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(72627/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea1
  rw [← signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)] at harea1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea1
  have hprojx : projectedGap (hull a h b c e f X) 2 5 .x false (0) := S.projection_order (by decide +kernel)
  have hdirx := S.axis_gap hcross .x (by norm_num) hprojx
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdirx
  have hsignx : ((X 2).1-(X 1).1) ≤ 0 := by linarith only [hdirx]
  have hboundx00 : (635803/1000000) ≤ h := (by have hh := (hbox 5).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hboundx01 : (X 3).2 ≤ (66269/100000) := (by have hh := (hbox 13).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hlowerx : (-26887/1000000) ≤ (h-(X 3).2) := by linarith only [hboundx00, hboundx01]
  have htx := mul_le_mul_of_nonpos_right hlowerx hsignx
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  obtain ⟨hj,hk,_⟩ := S.right_location
  obtain ⟨hx,hx1,hy,hy1⟩ := S.free_open 3
  have hSide := (S.side_gaps (by have hh := (hbox 1).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) (by have hh := (hbox 2).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).2.2.1
  have hprojy : projectedGap (hull a h b c e f X) 2 5 .y true (11625/47243) := by
    norm_num [projectedGap,Axis.coordinate,hull,hullLabel,cloud,max_def,min_def]
    split_ifs <;> linarith only [ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc,hj,hk,hx,hx1,hy,hy1,hSide]
  have hdiry := S.axis_gap hcross .y (by norm_num) hprojy
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdiry
  have hsigny : 0 ≤ ((X 2).2-(X 1).2) := by linarith only [hdiry,mul_nonneg (by norm_num : (0:ℝ) ≤ (11625/47243)) (abs_nonneg ((X 2).1-(X 1).1))]
  have hboundy10 : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have huppery : ((X 3).1-0) ≤ (1) := by linarith only [hboundy10]
  have hty := mul_le_mul_of_nonneg_right huppery hsigny
  norm_num [IntervalCertificate.Polynomial.eval,physical] at htx hty ⊢
  nlinarith only [harea0,harea1,htx,hty]

def factor14 : Polynomial := [((1),[0]), ((-133149/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (26099/200000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106957/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (204899/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (204899/250000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (391493/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (635803/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(299463/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (299463/1000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr0' : (261/2000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (52527/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (53479/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1739/2000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (808951/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (808951/1000000) := hfc.trans hr2'
  have hr0'' : (132479/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (426589/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53601/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867521/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (50401/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (50401/62500) := hfc.trans hr2''
  have hr0''' : (66503/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (85657/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107267/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433497/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (80573/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (80573/100000) := hfc.trans hr2'''
  have hr0'''' : (133149/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (85749/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26821/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (866851/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (100693/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (100693/125000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0'''']

def factor15 : Polynomial := [((1),[1]), ((-26821/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (26099/200000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106957/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (204899/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (204899/250000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (391493/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (635803/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(299463/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (299463/1000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr0' : (261/2000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (52527/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (53479/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1739/2000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (808951/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (808951/1000000) := hfc.trans hr2'
  have hr0'' : (132479/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (426589/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53601/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867521/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (50401/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (50401/62500) := hfc.trans hr2''
  have hr0''' : (66503/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (85657/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107267/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433497/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (80573/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (80573/100000) := hfc.trans hr2'''
  have hr0'''' : (133149/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (85749/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26821/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (866851/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (100693/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (100693/125000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1'''']

def factor16 : Polynomial := [((-1),[2]), ((100693/125000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (26099/200000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106957/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (204899/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (204899/250000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (391493/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (635803/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(299463/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (299463/1000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr0' : (261/2000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (52527/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (53479/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1739/2000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (808951/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (808951/1000000) := hfc.trans hr2'
  have hr0'' : (132479/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (426589/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53601/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867521/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (50401/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (50401/62500) := hfc.trans hr2''
  have hr0''' : (66503/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (85657/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107267/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433497/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (80573/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (80573/100000) := hfc.trans hr2'''
  have hr0'''' : (133149/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (85749/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26821/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (866851/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (100693/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (100693/125000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr2'''']

def factor17 : Polynomial := [((-1),[4]), ((100693/125000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (26099/200000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106957/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (204899/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (204899/250000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (391493/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (635803/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(299463/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (299463/1000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr0' : (261/2000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (52527/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (53479/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1739/2000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (808951/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (808951/1000000) := hfc.trans hr2'
  have hr0'' : (132479/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (426589/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53601/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867521/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (50401/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (50401/62500) := hfc.trans hr2''
  have hr0''' : (66503/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (85657/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107267/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433497/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (80573/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (80573/100000) := hfc.trans hr2'''
  have hr0'''' : (133149/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (85749/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26821/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (866851/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (100693/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (100693/125000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr3'''']

def factor18 : Polynomial := [((1),[13]), ((-85749/200000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (26099/200000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106957/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (204899/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (204899/250000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (391493/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (635803/1000000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(299463/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (299463/1000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr0' : (261/2000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (52527/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (53479/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1739/2000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (808951/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (808951/1000000) := hfc.trans hr2'
  have hr0'' : (132479/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (426589/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (701993/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53601/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (867521/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (50401/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (50401/62500) := hfc.trans hr2''
  have hr0''' : (66503/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (85657/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (349607/500000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107267/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (433497/500000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (80573/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (80573/100000) := hfc.trans hr2'''
  have hr0'''' : (133149/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (85749/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (698463/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26821/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (866851/1000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (100693/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (100693/125000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr5'''']

def factor19 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-279/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-127919/1000000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(127919/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]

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
   factor23_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,1,false,(183853/500000)⟩, ⟨0,13,true,(52527/125000)⟩,
   ⟨1,2,false,(808951/1000000)⟩, ⟨1,3,true,(166571/250000)⟩,
   ⟨1,12,true,(449847/500000)⟩, ⟨1,13,false,(165233/250000)⟩,
   ⟨2,4,true,(25457/40000)⟩, ⟨3,9,true,(161717/1000000)⟩]

def state0 : Box := [((26099/200000),(164899/250000)), ((106957/1000000),(183853/500000)), ((77757/125000),(808951/1000000)), ((166571/250000),(907/1000)), ((25457/40000),(204899/250000)), ((635803/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((1033/2500),(181651/250000)), ((161717/1000000),(407629/1000000)), ((21391/200000),(482129/1000000)), ((89357/250000),(221633/250000)), ((449847/500000),(1)), ((52527/125000),(165233/250000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨4,8,true,(212729/500000)⟩, ⟨5,11,true,(365249/1000000)⟩,
   ⟨6,11,true,(369571/1000000)⟩, ⟨7,8,true,(464089/1000000)⟩,
   ⟨8,8,false,(720291/1000000)⟩, ⟨9,9,false,(394043/1000000)⟩,
   ⟨10,10,false,(56081/125000)⟩, ⟨11,5,true,(166571/250000)⟩]

def state1 : Box := [((26099/200000),(164899/250000)), ((106957/1000000),(183853/500000)), ((77757/125000),(808951/1000000)), ((166571/250000),(907/1000)), ((25457/40000),(204899/250000)), ((166571/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((464089/1000000),(720291/1000000)), ((161717/1000000),(394043/1000000)), ((21391/200000),(56081/125000)), ((369571/1000000),(221633/250000)), ((449847/500000),(1)), ((52527/125000),(165233/250000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨12,2,true,(25457/40000)⟩, ⟨12,4,false,(808951/1000000)⟩,
   ⟨13,11,true,(9587/25000)⟩, ⟨14,0,true,(133149/1000000)⟩,
   ⟨15,1,true,(26821/250000)⟩, ⟨16,2,false,(100693/125000)⟩,
   ⟨17,4,false,(100693/125000)⟩, ⟨18,13,true,(85749/200000)⟩]

def state2 : Box := [((133149/1000000),(164899/250000)), ((26821/250000),(183853/500000)), ((25457/40000),(100693/125000)), ((166571/250000),(907/1000)), ((25457/40000),(100693/125000)), ((166571/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((464089/1000000),(720291/1000000)), ((161717/1000000),(394043/1000000)), ((21391/200000),(56081/125000)), ((9587/25000),(221633/250000)), ((449847/500000),(1)), ((85749/200000),(165233/250000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,0,true,(33297/250000)⟩, ⟨20,0,false,(653651/1000000)⟩,
   ⟨0,1,false,(352453/1000000)⟩, ⟨0,13,true,(42887/100000)⟩,
   ⟨1,2,false,(805493/1000000)⟩, ⟨1,3,true,(684663/1000000)⟩,
   ⟨1,12,true,(7287/8000)⟩, ⟨1,13,false,(651207/1000000)⟩]

def state3 : Box := [((33297/250000),(653651/1000000)), ((26821/250000),(352453/1000000)), ((25457/40000),(805493/1000000)), ((684663/1000000),(907/1000)), ((25457/40000),(100693/125000)), ((166571/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((464089/1000000),(720291/1000000)), ((161717/1000000),(394043/1000000)), ((21391/200000),(56081/125000)), ((9587/25000),(221633/250000)), ((7287/8000),(1)), ((42887/100000),(651207/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨2,4,true,(642649/1000000)⟩, ⟨3,9,true,(81297/500000)⟩,
   ⟨21,11,false,(884551/1000000)⟩, ⟨22,10,true,(107289/1000000)⟩,
   ⟨23,11,true,(397583/1000000)⟩, ⟨7,8,true,(465221/1000000)⟩,
   ⟨8,8,false,(356257/500000)⟩, ⟨9,9,false,(374731/1000000)⟩]

def state4 : Box := [((33297/250000),(653651/1000000)), ((26821/250000),(352453/1000000)), ((25457/40000),(805493/1000000)), ((684663/1000000),(907/1000)), ((642649/1000000),(100693/125000)), ((166571/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((465221/1000000),(356257/500000)), ((81297/500000),(374731/1000000)), ((107289/1000000),(56081/125000)), ((397583/1000000),(884551/1000000)), ((7287/8000),(1)), ((42887/100000),(651207/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨10,10,false,(217899/500000)⟩, ⟨11,5,true,(684663/1000000)⟩,
   ⟨12,2,true,(642649/1000000)⟩, ⟨12,4,false,(805493/1000000)⟩,
   ⟨20,0,false,(653629/1000000)⟩, ⟨0,1,false,(69127/200000)⟩,
   ⟨0,13,true,(428901/1000000)⟩, ⟨1,2,false,(20137/25000)⟩]

def state5 : Box := [((33297/250000),(653629/1000000)), ((26821/250000),(69127/200000)), ((642649/1000000),(20137/25000)), ((684663/1000000),(907/1000)), ((642649/1000000),(805493/1000000)), ((684663/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((465221/1000000),(356257/500000)), ((81297/500000),(374731/1000000)), ((107289/1000000),(217899/500000)), ((397583/1000000),(884551/1000000)), ((7287/8000),(1)), ((428901/1000000),(651207/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨1,3,true,(689149/1000000)⟩, ⟨1,12,true,(114271/125000)⟩,
   ⟨1,13,false,(20211/31250)⟩, ⟨2,4,true,(128743/200000)⟩,
   ⟨4,8,true,(4787/10000)⟩, ⟨23,11,true,(419423/1000000)⟩,
   ⟨8,8,false,(142497/200000)⟩, ⟨9,9,false,(369837/1000000)⟩]

def state6 : Box := [((33297/250000),(653629/1000000)), ((26821/250000),(69127/200000)), ((642649/1000000),(20137/25000)), ((689149/1000000),(907/1000)), ((128743/200000),(805493/1000000)), ((684663/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4787/10000),(142497/200000)), ((81297/500000),(369837/1000000)), ((107289/1000000),(217899/500000)), ((419423/1000000),(884551/1000000)), ((114271/125000),(1)), ((428901/1000000),(20211/31250))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨10,10,false,(435751/1000000)⟩, ⟨11,5,true,(689149/1000000)⟩,
   ⟨12,2,true,(128743/200000)⟩, ⟨12,4,false,(20137/25000)⟩]

def state7 : Box := [((33297/250000),(653629/1000000)), ((26821/250000),(69127/200000)), ((128743/200000),(20137/25000)), ((689149/1000000),(907/1000)), ((128743/200000),(20137/25000)), ((689149/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4787/10000),(142497/200000)), ((81297/500000),(369837/1000000)), ((107289/1000000),(435751/1000000)), ((419423/1000000),(884551/1000000)), ((114271/125000),(1)), ((428901/1000000),(20211/31250))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state7.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  exact refineBox_sound h6 hf cuts7_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppStage1.Coordinates
