module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhllStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! The coordinate refinements following BC_FH/rpmpmmpLHLL-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhllStage0.Coordinates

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

def factor1 : Polynomial := [((1),[5]), ((-1),[0]), ((-442973/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(442973/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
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

def factor3 : Polynomial := [((1),[2]), ((-1),[1]), ((-208747/500000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(208747/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((349549/500000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(349549/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-35961/125000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(35961/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[8, 11]), ((-1),[1, 11]), ((-1),[9, 10]), ((1),[1, 9]), ((-108473/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(108473/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[8, 11]), ((1),[2, 11]), ((1),[9, 10]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-105461/500000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(105461/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor16 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor17 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[0]), ((-64097/500000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (121539/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (52933/500000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (870993/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (870993/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1545591/2000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (121541/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (104009/250000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (42103/50000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(150451/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (150451/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr0' : (30387/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (30387/250000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (71401/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (260499/400000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (435463/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (435463/500000) := hfc.trans hr2'
  have hr0'' : (5109/40000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (5109/40000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (14417/100000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1290141/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (869809/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (869809/1000000) := hfc.trans hr2''
  have hr0''' : (64081/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (64081/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (36067/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289267/2000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (86973/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (86973/100000) := hfc.trans hr2'''
  have hr0'''' : (64097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (64097/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (5771/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289203/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (217431/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (217431/250000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0'''']

def factor19 : Polynomial := [((1),[1]), ((-5771/40000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (121539/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (52933/500000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (870993/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (870993/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1545591/2000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (121541/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (104009/250000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (42103/50000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(150451/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (150451/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr0' : (30387/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (30387/250000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (71401/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (260499/400000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (435463/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (435463/500000) := hfc.trans hr2'
  have hr0'' : (5109/40000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (5109/40000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (14417/100000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1290141/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (869809/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (869809/1000000) := hfc.trans hr2''
  have hr0''' : (64081/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (64081/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (36067/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289267/2000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (86973/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (86973/100000) := hfc.trans hr2'''
  have hr0'''' : (64097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (64097/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (5771/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289203/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (217431/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (217431/250000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1'''']

def factor20 : Polynomial := [((-1),[2]), ((217431/250000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (121539/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (52933/500000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (870993/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (870993/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1545591/2000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (121541/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (104009/250000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (42103/50000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(150451/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (150451/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr0' : (30387/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (30387/250000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (71401/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (260499/400000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (435463/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (435463/500000) := hfc.trans hr2'
  have hr0'' : (5109/40000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (5109/40000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (14417/100000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1290141/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (869809/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (869809/1000000) := hfc.trans hr2''
  have hr0''' : (64081/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (64081/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (36067/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289267/2000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (86973/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (86973/100000) := hfc.trans hr2'''
  have hr0'''' : (64097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (64097/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (5771/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289203/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (217431/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (217431/250000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr2'''']

def factor21 : Polynomial := [((-1),[4]), ((217431/250000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (121539/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (52933/500000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (870993/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (870993/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1545591/2000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (121541/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (104009/250000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (42103/50000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(150451/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (150451/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr0' : (30387/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (30387/250000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (71401/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (260499/400000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (435463/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (435463/500000) := hfc.trans hr2'
  have hr0'' : (5109/40000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (5109/40000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (14417/100000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1290141/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (869809/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (869809/1000000) := hfc.trans hr2''
  have hr0''' : (64081/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (64081/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (36067/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289267/2000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (86973/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (86973/100000) := hfc.trans hr2'''
  have hr0'''' : (64097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (64097/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (5771/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289203/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (217431/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (217431/250000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr3'''']

def factor22 : Polynomial := [((1),[13]), ((-64097/500000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (121539/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (52933/500000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (870993/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (870993/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1545591/2000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (121541/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (104009/250000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (42103/50000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(150451/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (150451/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr0' : (30387/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (30387/250000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (765127/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (71401/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (260499/400000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (435463/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (435463/500000) := hfc.trans hr2'
  have hr0'' : (5109/40000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (5109/40000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (182031/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (14417/100000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1290141/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (869809/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (869809/1000000) := hfc.trans hr2''
  have hr0''' : (64081/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (64081/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (725639/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (36067/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289267/2000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (86973/100000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (86973/100000) := hfc.trans hr2'''
  have hr0'''' : (64097/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (64097/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (362731/500000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (5771/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1289203/2000000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (217431/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (217431/250000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr5'''']

def factor23 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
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
  [⟨0,1,true,(357/2500)⟩, ⟨1,0,false,(329823/1000000)⟩,
   ⟨1,5,true,(17641/31250)⟩, ⟨2,13,true,(127713/1000000)⟩,
   ⟨3,1,false,(453499/1000000)⟩, ⟨4,2,false,(217453/250000)⟩,
   ⟨4,12,true,(764741/1000000)⟩, ⟨5,3,false,(158333/200000)⟩]

def state0 : Box := [((121539/1000000),(329823/1000000)), ((357/2500),(453499/1000000)), ((592493/1000000),(217453/250000)), ((104009/250000),(158333/200000)), ((592493/1000000),(870993/1000000)), ((17641/31250),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176969/500000),(174631/250000)), ((318669/1000000),(129693/200000)), ((845329/2000000),(20973/31250)), ((654577/1000000),(905167/1000000)), ((764741/1000000),(1)), ((127713/1000000),(840139/2000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,9,false,(78089/125000)⟩, ⟨7,11,false,(22521/25000)⟩,
   ⟨8,8,true,(181107/500000)⟩, ⟨9,8,false,(139259/200000)⟩,
   ⟨10,10,false,(329977/500000)⟩, ⟨11,9,true,(321209/1000000)⟩,
   ⟨12,4,true,(297891/500000)⟩, ⟨12,11,true,(327301/500000)⟩]

def state1 : Box := [((121539/1000000),(329823/1000000)), ((357/2500),(453499/1000000)), ((592493/1000000),(217453/250000)), ((104009/250000),(158333/200000)), ((297891/500000),(870993/1000000)), ((17641/31250),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((181107/500000),(139259/200000)), ((321209/1000000),(78089/125000)), ((845329/2000000),(329977/500000)), ((327301/500000),(22521/25000)), ((764741/1000000),(1)), ((127713/1000000),(840139/2000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,8,true,(381301/1000000)⟩, ⟨14,9,false,(545301/1000000)⟩,
   ⟨15,3,false,(193199/250000)⟩, ⟨16,2,true,(297891/500000)⟩,
   ⟨16,4,false,(217453/250000)⟩, ⟨17,3,true,(433971/1000000)⟩,
   ⟨18,0,true,(64097/500000)⟩, ⟨19,1,true,(5771/40000)⟩]

def state2 : Box := [((64097/500000),(329823/1000000)), ((5771/40000),(453499/1000000)), ((297891/500000),(217453/250000)), ((433971/1000000),(193199/250000)), ((297891/500000),(217453/250000)), ((17641/31250),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((381301/1000000),(139259/200000)), ((321209/1000000),(545301/1000000)), ((845329/2000000),(329977/500000)), ((327301/500000),(22521/25000)), ((764741/1000000),(1)), ((127713/1000000),(840139/2000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨20,2,false,(217431/250000)⟩, ⟨21,4,false,(217431/250000)⟩,
   ⟨22,13,true,(64097/500000)⟩, ⟨1,5,true,(571167/1000000)⟩,
   ⟨3,1,false,(45223/100000)⟩, ⟨4,2,false,(34229/40000)⟩,
   ⟨4,12,true,(783177/1000000)⟩, ⟨7,11,false,(890093/1000000)⟩]

def state3 : Box := [((64097/500000),(329823/1000000)), ((5771/40000),(45223/100000)), ((297891/500000),(34229/40000)), ((433971/1000000),(193199/250000)), ((297891/500000),(217431/250000)), ((571167/1000000),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((381301/1000000),(139259/200000)), ((321209/1000000),(545301/1000000)), ((845329/2000000),(329977/500000)), ((327301/500000),(890093/1000000)), ((783177/1000000),(1)), ((64097/500000),(840139/2000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨9,8,false,(340297/500000)⟩, ⟨10,10,false,(41079/62500)⟩,
   ⟨11,9,true,(337787/1000000)⟩, ⟨12,4,true,(302849/500000)⟩,
   ⟨12,10,false,(130681/200000)⟩, ⟨12,11,true,(1647/2500)⟩,
   ⟨13,8,true,(393137/1000000)⟩, ⟨14,9,false,(270563/500000)⟩]

def state4 : Box := [((64097/500000),(329823/1000000)), ((5771/40000),(45223/100000)), ((297891/500000),(34229/40000)), ((433971/1000000),(193199/250000)), ((302849/500000),(217431/250000)), ((571167/1000000),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((393137/1000000),(340297/500000)), ((337787/1000000),(270563/500000)), ((845329/2000000),(130681/200000)), ((1647/2500),(890093/1000000)), ((783177/1000000),(1)), ((64097/500000),(840139/2000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨16,2,true,(302849/500000)⟩, ⟨16,4,false,(34229/40000)⟩,
   ⟨17,3,true,(434719/1000000)⟩, ⟨23,0,true,(65359/500000)⟩,
   ⟨0,1,true,(72421/500000)⟩, ⟨1,5,true,(573691/1000000)⟩,
   ⟨2,13,true,(130823/1000000)⟩, ⟨3,1,false,(438231/1000000)⟩]

def state5 : Box := [((65359/500000),(329823/1000000)), ((72421/500000),(438231/1000000)), ((302849/500000),(34229/40000)), ((434719/1000000),(193199/250000)), ((302849/500000),(34229/40000)), ((573691/1000000),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((393137/1000000),(340297/500000)), ((337787/1000000),(270563/500000)), ((845329/2000000),(130681/200000)), ((1647/2500),(890093/1000000)), ((783177/1000000),(1)), ((130823/1000000),(840139/2000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨4,2,false,(171027/200000)⟩, ⟨4,12,true,(792789/1000000)⟩,
   ⟨7,11,false,(220009/250000)⟩, ⟨9,8,false,(672027/1000000)⟩,
   ⟨10,10,false,(644733/1000000)⟩, ⟨11,9,true,(5363/15625)⟩,
   ⟨12,4,true,(153611/250000)⟩, ⟨12,10,false,(78831/125000)⟩]

def state6 : Box := [((65359/500000),(329823/1000000)), ((72421/500000),(438231/1000000)), ((302849/500000),(171027/200000)), ((434719/1000000),(193199/250000)), ((153611/250000),(34229/40000)), ((573691/1000000),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((393137/1000000),(672027/1000000)), ((5363/15625),(270563/500000)), ((845329/2000000),(78831/125000)), ((1647/2500),(220009/250000)), ((792789/1000000),(1)), ((130823/1000000),(840139/2000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨12,11,true,(334379/500000)⟩, ⟨13,8,true,(24939/62500)⟩,
   ⟨14,9,false,(10781/20000)⟩, ⟨16,2,true,(153611/250000)⟩,
   ⟨16,4,false,(171027/200000)⟩, ⟨17,3,true,(435007/1000000)⟩]

def state7 : Box := [((65359/500000),(329823/1000000)), ((72421/500000),(438231/1000000)), ((153611/250000),(171027/200000)), ((435007/1000000),(193199/250000)), ((153611/250000),(171027/200000)), ((573691/1000000),(1545591/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((24939/62500),(672027/1000000)), ((5363/15625),(10781/20000)), ((845329/2000000),(78831/125000)), ((334379/500000),(220009/250000)), ((792789/1000000),(1)), ((130823/1000000),(840139/2000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhllStage0.Coordinates
