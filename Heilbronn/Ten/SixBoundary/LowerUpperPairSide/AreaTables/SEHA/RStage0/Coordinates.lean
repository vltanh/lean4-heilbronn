module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! The coordinate refinements following SE_HA/r-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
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

def factor4 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-279/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-279/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-104729/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(104729/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-104729/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(104729/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor11 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[1]), ((-21139/200000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := S.contact_band_bounds (eLo := (3720/8963)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor13 : Polynomial := [((881577/1000000),[]), ((-1),[2])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := S.contact_band_bounds (eLo := (3720/8963)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor14 : Polynomial := [((881577/1000000),[]), ((-1),[4])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := S.contact_band_bounds (eLo := (3720/8963)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.2.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor15 : Polynomial := [((1),[12]), ((-71/100),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := S.right_abscissa
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[10]), ((1),[8]), ((-669548013/3177965500),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  obtain ⟨_,hah,_,_,hbc,_,_,_,_,_⟩ := S.anchors
  have hp := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hp
  rw [← signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)] at hp
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hp
  have hq := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hq
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hq
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hq
  have hu := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),false,(6355931/7199441)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hu
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hu
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
  have hd : ((93/500) : ℝ) ≤ (h-a)*(-((X 2).1-(X 1).1)) := by nlinarith only [hp,hq]
  have hm : h-a ≤ ((6355931/7199441) : ℝ) := by linarith only [hu]
  have hx := distance_of_clearance (by norm_num : (0:ℝ) < (93/500)) (sub_pos.mpr hah) hm hd
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hx ⊢
  linarith only [hx]

def factor17 : Polynomial := [((1),[0]), ((-59907/500000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (843510/7199441) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (930/8963) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (814/907) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (907/1000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (756038013/6452372000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (3720/8963) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (93/1000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr3' : f ≤ (814/907) := hfc.trans hr2
  have hr0' : (29293/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (6452372/8129441)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr1' : (105343/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (220707/250000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (882253/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (882253/1000000) := hfc.trans hr2'
  have hr0'' : (14963/125000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (77691/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5' : (14963/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (77691/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (52823/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (110037/125000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (1411/1600) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (1411/1600) := hfc.trans hr2''
  have hr0''' : (11981/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (776229/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5'' : (11981/100000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (776229/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (105659/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (88019/100000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (881859/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (881859/1000000) := hfc.trans hr2'''
  have hr0'''' : (59907/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (3881/5000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5''' : (59907/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (3881/5000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr2'''' : c ≤ (440929/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''''' : f ≤ (440929/500000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0'''']

def factor18 : Polynomial := [((1),[13]), ((-59907/500000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (843510/7199441) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (930/8963) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (814/907) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (907/1000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (756038013/6452372000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (3720/8963) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (93/1000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr3' : f ≤ (814/907) := hfc.trans hr2
  have hr0' : (29293/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (6452372/8129441)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr1' : (105343/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (220707/250000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (882253/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (882253/1000000) := hfc.trans hr2'
  have hr0'' : (14963/125000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (77691/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5' : (14963/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (77691/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (52823/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (110037/125000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (1411/1600) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (1411/1600) := hfc.trans hr2''
  have hr0''' : (11981/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (776229/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5'' : (11981/100000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (776229/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (105659/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (88019/100000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (881859/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (881859/1000000) := hfc.trans hr2'''
  have hr0'''' : (59907/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (3881/5000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5''' : (59907/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (3881/5000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr2'''' : c ≤ (440929/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''''' : f ≤ (440929/500000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr5''']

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

def factor20 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]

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
   factor22_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,false,(220707/250000)⟩, ⟨0,1,true,(52671/500000)⟩,
   ⟨1,4,true,(52671/500000)⟩, ⟨2,1,false,(774921/1000000)⟩,
   ⟨2,13,true,(58703/500000)⟩, ⟨3,2,false,(441109/500000)⟩,
   ⟨3,12,true,(277913/500000)⟩, ⟨4,9,true,(11971/100000)⟩]

def state0 : Box := [((843510/7199441),(220707/250000)), ((52671/500000),(774921/1000000)), ((93/250),(441109/500000)), ((3720/8963),(907/1000)), ((52671/500000),(907/1000)), ((3720/8963),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((669548013/6355931000),(907/1000)), ((11971/100000),(907/1000)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((277913/500000),(1)), ((58703/500000),(119149/157000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,0,false,(692393/1000000)⟩, ⟨5,5,true,(42477/100000)⟩,
   ⟨5,8,true,(158013/500000)⟩, ⟨6,11,true,(11971/100000)⟩,
   ⟨7,10,false,(49799/62500)⟩, ⟨7,13,false,(595149/1000000)⟩,
   ⟨8,9,false,(865881/1000000)⟩, ⟨9,11,false,(35419/40000)⟩]

def state1 : Box := [((843510/7199441),(692393/1000000)), ((52671/500000),(774921/1000000)), ((93/250),(441109/500000)), ((3720/8963),(907/1000)), ((52671/500000),(907/1000)), ((42477/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158013/500000),(907/1000)), ((11971/100000),(865881/1000000)), ((669548013/6355931000),(49799/62500)), ((11971/100000),(35419/40000)), ((277913/500000),(1)), ((58703/500000),(595149/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨10,4,false,(441109/500000)⟩, ⟨11,1,false,(589857/1000000)⟩,
   ⟨11,3,true,(415801/1000000)⟩, ⟨12,1,true,(21139/200000)⟩,
   ⟨13,2,false,(881577/1000000)⟩, ⟨14,4,false,(881577/1000000)⟩,
   ⟨15,12,true,(71/100)⟩, ⟨16,10,false,(174079/250000)⟩]

def state2 : Box := [((843510/7199441),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((415801/1000000),(907/1000)), ((52671/500000),(881577/1000000)), ((42477/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158013/500000),(907/1000)), ((11971/100000),(865881/1000000)), ((669548013/6355931000),(174079/250000)), ((11971/100000),(35419/40000)), ((71/100),(1)), ((58703/500000),(595149/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨17,0,true,(59907/500000)⟩, ⟨18,13,true,(59907/500000)⟩,
   ⟨19,0,true,(119863/1000000)⟩, ⟨1,4,true,(21133/200000)⟩,
   ⟨2,13,true,(119863/1000000)⟩, ⟨4,9,true,(119863/1000000)⟩,
   ⟨5,5,true,(42747/100000)⟩, ⟨5,8,true,(79249/250000)⟩]

def state3 : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((415801/1000000),(907/1000)), ((21133/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865881/1000000)), ((669548013/6355931000),(174079/250000)), ((11971/100000),(35419/40000)), ((71/100),(1)), ((119863/1000000),(595149/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨6,11,true,(119863/1000000)⟩, ⟨7,10,false,(645551/1000000)⟩,
   ⟨20,10,true,(21133/200000)⟩, ⟨8,9,false,(865791/1000000)⟩,
   ⟨9,11,false,(177089/200000)⟩, ⟨21,11,true,(212863/1000000)⟩,
   ⟨22,4,true,(21139/200000)⟩, ⟨11,3,true,(83193/200000)⟩]

def state4 : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595149/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨7,13,false,(595037/1000000)⟩]

def state5 : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state5.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  exact refineBox_sound h4 hf cuts5_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RStage0.Coordinates
