module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! The coordinate refinements following BC_FH/rmpppmmmpL-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-5612/15625),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(5612/15625)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-314987/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(314987/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2]), ((-1),[1]), ((-89083/250000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(89083/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor4 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((721/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-700869/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(700869/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((721/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-168709/500000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(168709/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-34639/200000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(34639/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-314851/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(314851/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[8, 11]), ((1),[2, 11]), ((1),[9, 10]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor14 : Polynomial := [((1),[0]), ((-15037/125000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (120281/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (105707/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (219709/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (219709/250000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (120281/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (83193/200000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (887667/1000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (279/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr0' : (12029/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (773129/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (12029/100000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (773129/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (26429/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (87971/100000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (109851/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (109851/125000) := hfc.trans hr2'
  have hr0'' : (15037/125000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (193273/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (15037/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (193273/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (105717/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (109963/125000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (878807/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (878807/1000000) := hfc.trans hr2''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0'']

def factor15 : Polynomial := [((1),[1]), ((-105717/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (120281/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (105707/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (219709/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (219709/250000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (120281/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (83193/200000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (887667/1000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (279/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr0' : (12029/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (773129/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (12029/100000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (773129/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (26429/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (87971/100000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (109851/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (109851/125000) := hfc.trans hr2'
  have hr0'' : (15037/125000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (193273/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (15037/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (193273/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (105717/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (109963/125000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (878807/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (878807/1000000) := hfc.trans hr2''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1'']

def factor16 : Polynomial := [((1),[13]), ((-15037/125000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (120281/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (105707/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (219709/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (219709/250000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (120281/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (83193/200000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (887667/1000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (279/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr0' : (12029/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (773129/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (12029/100000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (773129/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (26429/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (87971/100000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (109851/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (109851/125000) := hfc.trans hr2'
  have hr0'' : (15037/125000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (193273/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (15037/125000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (193273/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (105717/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (109963/125000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (878807/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (878807/1000000) := hfc.trans hr2''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr5'']

def factor17 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-32103/100000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(32103/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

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
  [⟨0,0,false,(295657/500000)⟩, ⟨0,5,true,(528967/1000000)⟩,
   ⟨1,13,false,(14317/25000)⟩, ⟨2,1,false,(65313/125000)⟩,
   ⟨3,2,false,(87881/100000)⟩, ⟨4,3,false,(443021/500000)⟩,
   ⟨5,4,true,(33901/62500)⟩, ⟨6,3,false,(883/1000)⟩]

def state0 : Box := [((120281/1000000),(295657/500000)), ((105707/1000000),(65313/125000)), ((107559/200000),(87881/100000)), ((83193/200000),(883/1000)), ((33901/62500),(219709/250000)), ((528967/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((290863/1000000),(45603/62500)), ((213281/1000000),(154569/250000)), ((97499/500000),(437631/1000000)), ((544491/1000000),(907/1000)), ((71/100),(1)), ((120281/1000000),(14317/25000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,9,false,(616063/1000000)⟩, ⟨8,11,false,(894179/1000000)⟩,
   ⟨9,10,true,(63/320)⟩, ⟨10,11,true,(31191/50000)⟩,
   ⟨11,8,false,(334787/500000)⟩, ⟨12,8,true,(36481/125000)⟩,
   ⟨13,2,true,(33901/62500)⟩, ⟨13,4,false,(87881/100000)⟩]

def state1 : Box := [((120281/1000000),(295657/500000)), ((105707/1000000),(65313/125000)), ((33901/62500),(87881/100000)), ((83193/200000),(883/1000)), ((33901/62500),(87881/100000)), ((528967/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((36481/125000),(334787/500000)), ((213281/1000000),(616063/1000000)), ((63/320),(437631/1000000)), ((31191/50000),(894179/1000000)), ((71/100),(1)), ((120281/1000000),(14317/25000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨14,0,true,(15037/125000)⟩, ⟨15,1,true,(105717/1000000)⟩,
   ⟨16,13,true,(15037/125000)⟩, ⟨0,0,false,(295651/500000)⟩,
   ⟨0,5,true,(264497/500000)⟩, ⟨1,13,false,(568013/1000000)⟩,
   ⟨2,1,false,(261239/500000)⟩, ⟨3,2,false,(439033/500000)⟩]

def state2 : Box := [((15037/125000),(295651/500000)), ((105717/1000000),(261239/500000)), ((33901/62500),(439033/500000)), ((83193/200000),(883/1000)), ((33901/62500),(87881/100000)), ((264497/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((36481/125000),(334787/500000)), ((213281/1000000),(616063/1000000)), ((63/320),(437631/1000000)), ((31191/50000),(894179/1000000)), ((71/100),(1)), ((15037/125000),(568013/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨3,12,true,(710077/1000000)⟩, ⟨4,3,false,(882977/1000000)⟩,
   ⟨5,4,true,(67887/125000)⟩, ⟨6,3,false,(441267/500000)⟩,
   ⟨7,9,false,(154013/250000)⟩, ⟨17,1,false,(129761/250000)⟩,
   ⟨10,11,true,(311957/500000)⟩, ⟨11,8,false,(669007/1000000)⟩]

def state3 : Box := [((15037/125000),(295651/500000)), ((105717/1000000),(129761/250000)), ((33901/62500),(439033/500000)), ((83193/200000),(441267/500000)), ((67887/125000),(87881/100000)), ((264497/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((36481/125000),(669007/1000000)), ((213281/1000000),(154013/250000)), ((63/320),(437631/1000000)), ((311957/500000),(894179/1000000)), ((710077/1000000),(1)), ((15037/125000),(568013/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨18,9,true,(13331/62500)⟩, ⟨12,8,true,(36501/125000)⟩,
   ⟨13,2,true,(67887/125000)⟩, ⟨13,4,false,(439033/500000)⟩,
   ⟨19,3,true,(16639/40000)⟩, ⟨20,0,true,(120411/1000000)⟩,
   ⟨21,1,true,(105731/1000000)⟩, ⟨0,0,false,(147739/250000)⟩]

def state4 : Box := [((120411/1000000),(147739/250000)), ((105731/1000000),(129761/250000)), ((67887/125000),(439033/500000)), ((16639/40000),(441267/500000)), ((67887/125000),(439033/500000)), ((264497/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((36501/125000),(669007/1000000)), ((13331/62500),(154013/250000)), ((63/320),(437631/1000000)), ((311957/500000),(894179/1000000)), ((710077/1000000),(1)), ((15037/125000),(568013/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨0,5,true,(105891/200000)⟩, ⟨1,13,false,(567547/1000000)⟩,
   ⟨22,13,true,(60207/500000)⟩, ⟨3,2,false,(219493/250000)⟩,
   ⟨3,12,true,(355407/500000)⟩, ⟨4,3,false,(441073/500000)⟩,
   ⟨5,4,true,(543471/1000000)⟩, ⟨6,3,false,(881903/1000000)⟩]

def state5 : Box := [((120411/1000000),(147739/250000)), ((105731/1000000),(129761/250000)), ((67887/125000),(219493/250000)), ((16639/40000),(881903/1000000)), ((543471/1000000),(439033/500000)), ((105891/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((36501/125000),(669007/1000000)), ((13331/62500),(154013/250000)), ((63/320),(437631/1000000)), ((311957/500000),(894179/1000000)), ((355407/500000),(1)), ((60207/500000),(567547/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨7,9,false,(307863/500000)⟩, ⟨17,1,false,(10379/20000)⟩,
   ⟨8,11,false,(447043/500000)⟩, ⟨9,10,true,(24613/125000)⟩,
   ⟨10,11,true,(156039/250000)⟩, ⟨11,8,false,(668907/1000000)⟩,
   ⟨18,9,true,(213411/1000000)⟩, ⟨12,8,true,(292149/1000000)⟩]

def state6 : Box := [((120411/1000000),(147739/250000)), ((105731/1000000),(10379/20000)), ((67887/125000),(219493/250000)), ((16639/40000),(881903/1000000)), ((543471/1000000),(439033/500000)), ((105891/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((292149/1000000),(668907/1000000)), ((213411/1000000),(307863/500000)), ((24613/125000),(437631/1000000)), ((156039/250000),(447043/500000)), ((355407/500000),(1)), ((60207/500000),(567547/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨13,2,true,(543471/1000000)⟩, ⟨13,4,false,(219493/250000)⟩]

def state7 : Box := [((120411/1000000),(147739/250000)), ((105731/1000000),(10379/20000)), ((543471/1000000),(219493/250000)), ((16639/40000),(881903/1000000)), ((543471/1000000),(219493/250000)), ((105891/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((292149/1000000),(668907/1000000)), ((213411/1000000),(307863/500000)), ((24613/125000),(437631/1000000)), ((156039/250000),(447043/500000)), ((355407/500000),(1)), ((60207/500000),(567547/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage0.Coordinates
