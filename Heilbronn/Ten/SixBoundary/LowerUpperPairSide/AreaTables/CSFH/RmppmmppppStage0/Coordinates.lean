module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! The coordinate refinements following CS_FH/rmppmmpppp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-514159/1000000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(514159/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-334503/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(334503/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-14241/50000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(14241/50000)⟩ : Endpoint) (by decide +kernel)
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

def factor4 : Polynomial := [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5]), ((-709833/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(709833/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((73189/125000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(51811/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2]), ((73189/125000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(73189/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-49607/500000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(49607/500000)⟩ : Endpoint) (by decide +kernel)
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

def factor9 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-149923/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(149923/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-89569/200000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(89569/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-261661/1000000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(261661/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-137561/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(137561/1000000)⟩ : Endpoint) (by decide +kernel)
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

def factor16 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-51917/500000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(51917/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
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

def factor18 : Polynomial := [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-419841/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(419841/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12]), ((-183867/500000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(183867/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[0]), ((-26237/200000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (26099/200000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106957/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (204899/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (732687/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (78301/200000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (60691/100000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(14241/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (14241/50000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr5' : (399669/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (53479/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1739/2000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (51043/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'' : (26207/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (70973/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (401307/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (70973/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (107023/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (173793/200000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (408047/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0''' : (131157/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (709071/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (5021/12500) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (709071/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (53519/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (868843/1000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (815959/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'''' : (26237/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (708921/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (80353/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (708921/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (53521/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (173763/200000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (101991/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0'''']

def factor22 : Polynomial := [((1),[1]), ((-53521/500000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (26099/200000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106957/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (204899/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (732687/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (78301/200000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (60691/100000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(14241/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (14241/50000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr5' : (399669/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (53479/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1739/2000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (51043/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'' : (26207/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (70973/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (401307/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (70973/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (107023/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (173793/200000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (408047/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0''' : (131157/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (709071/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (5021/12500) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (709071/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (53519/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (868843/1000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (815959/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'''' : (26237/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (708921/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (80353/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (708921/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (53521/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (173763/200000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (101991/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1'''']

def factor23 : Polynomial := [((-1),[2]), ((101991/125000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (26099/200000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106957/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (204899/250000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (732687/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (78301/200000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (60691/100000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(14241/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (14241/50000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr5' : (399669/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (712639/1000000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (53479/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (1739/2000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2' : c ≤ (51043/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'' : (26207/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (70973/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (401307/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (70973/100000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (107023/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (173793/200000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2'' : c ≤ (408047/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0''' : (131157/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (709071/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (5021/12500) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (709071/1000000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (53519/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (868843/1000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2''' : c ≤ (815959/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'''' : (26237/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (708921/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (80353/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (708921/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (53521/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (173763/200000)) (by norm_num)
    (by linarith only [hr4,hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (101991/125000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr2'''']

def factor24 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]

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
   factor26_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,false,(485841/1000000)⟩, ⟨0,5,true,(322327/500000)⟩,
   ⟨1,4,true,(76941/200000)⟩, ⟨2,2,true,(125657/250000)⟩,
   ⟨2,13,true,(399669/1000000)⟩, ⟨3,2,false,(51043/62500)⟩,
   ⟨3,12,true,(82433/100000)⟩, ⟨4,5,true,(332627/500000)⟩]

def state0 : Box := [((26099/200000),(485841/1000000)), ((106957/1000000),(201211/500000)), ((125657/250000),(51043/62500)), ((60691/100000),(907/1000)), ((76941/200000),(732687/1000000)), ((332627/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((503457/1000000),(204899/250000)), ((26099/200000),(143699/250000)), ((26881/200000),(8388/15625)), ((13029/31250),(894501/1000000)), ((82433/100000),(1)), ((399669/1000000),(719839/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨4,12,true,(850649/1000000)⟩, ⟨4,13,true,(4227/10000)⟩,
   ⟨5,4,false,(159799/250000)⟩, ⟨6,4,false,(627219/1000000)⟩,
   ⟨7,9,true,(13979/100000)⟩, ⟨8,3,true,(304997/500000)⟩,
   ⟨8,8,false,(807971/1000000)⟩, ⟨8,13,false,(359853/500000)⟩]

def state1 : Box := [((26099/200000),(485841/1000000)), ((106957/1000000),(201211/500000)), ((125657/250000),(51043/62500)), ((304997/500000),(907/1000)), ((76941/200000),(627219/1000000)), ((332627/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((503457/1000000),(807971/1000000)), ((13979/100000),(143699/250000)), ((26881/200000),(8388/15625)), ((13029/31250),(894501/1000000)), ((850649/1000000),(1)), ((4227/10000),(359853/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨9,11,false,(222657/250000)⟩, ⟨10,10,true,(172423/1000000)⟩,
   ⟨11,10,false,(251463/500000)⟩, ⟨12,11,true,(29677/62500)⟩,
   ⟨13,10,false,(220683/500000)⟩, ⟨13,11,true,(129449/250000)⟩,
   ⟨14,9,false,(278967/500000)⟩, ⟨15,8,true,(264917/500000)⟩]

def state2 : Box := [((26099/200000),(485841/1000000)), ((106957/1000000),(201211/500000)), ((125657/250000),(51043/62500)), ((304997/500000),(907/1000)), ((76941/200000),(627219/1000000)), ((332627/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((264917/500000),(807971/1000000)), ((13979/100000),(278967/500000)), ((172423/1000000),(220683/500000)), ((129449/250000),(222657/250000)), ((850649/1000000),(1)), ((4227/10000),(359853/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨16,11,false,(880131/1000000)⟩, ⟨17,9,false,(553353/1000000)⟩,
   ⟨18,11,false,(858671/1000000)⟩, ⟨19,9,false,(106177/200000)⟩,
   ⟨20,9,false,(483757/1000000)⟩, ⟨21,0,true,(26237/200000)⟩,
   ⟨22,1,true,(53521/500000)⟩, ⟨23,2,false,(101991/125000)⟩]

def state3 : Box := [((26237/200000),(485841/1000000)), ((53521/500000),(201211/500000)), ((125657/250000),(101991/125000)), ((304997/500000),(907/1000)), ((76941/200000),(627219/1000000)), ((332627/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((264917/500000),(807971/1000000)), ((13979/100000),(483757/1000000)), ((172423/1000000),(220683/500000)), ((129449/250000),(858671/1000000)), ((850649/1000000),(1)), ((4227/10000),(359853/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨1,0,false,(466689/1000000)⟩, ⟨1,4,true,(38501/100000)⟩,
   ⟨2,2,true,(251393/500000)⟩, ⟨3,2,false,(807971/1000000)⟩,
   ⟨4,5,true,(668291/1000000)⟩, ⟨4,12,true,(21269/25000)⟩,
   ⟨4,13,true,(422881/1000000)⟩, ⟨6,4,false,(313287/500000)⟩]

def state4 : Box := [((26237/200000),(466689/1000000)), ((53521/500000),(201211/500000)), ((251393/500000),(807971/1000000)), ((304997/500000),(907/1000)), ((38501/100000),(313287/500000)), ((668291/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((264917/500000),(807971/1000000)), ((13979/100000),(483757/1000000)), ((172423/1000000),(220683/500000)), ((129449/250000),(858671/1000000)), ((21269/25000),(1)), ((422881/1000000),(359853/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨7,9,true,(70773/500000)⟩, ⟨8,3,true,(620683/1000000)⟩,
   ⟨8,8,false,(807899/1000000)⟩, ⟨8,13,false,(354599/500000)⟩,
   ⟨24,8,false,(50491/62500)⟩, ⟨9,11,false,(425787/500000)⟩,
   ⟨10,10,true,(2157/12500)⟩, ⟨13,10,false,(41249/100000)⟩]

def state5 : Box := [((26237/200000),(466689/1000000)), ((53521/500000),(201211/500000)), ((251393/500000),(807971/1000000)), ((620683/1000000),(907/1000)), ((38501/100000),(313287/500000)), ((668291/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((264917/500000),(50491/62500)), ((70773/500000),(483757/1000000)), ((2157/12500),(41249/100000)), ((129449/250000),(425787/500000)), ((21269/25000),(1)), ((422881/1000000),(354599/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨13,11,true,(129721/250000)⟩, ⟨15,8,true,(538811/1000000)⟩,
   ⟨20,9,false,(475579/1000000)⟩, ⟨25,0,true,(132681/1000000)⟩,
   ⟨26,1,true,(53613/500000)⟩, ⟨1,0,false,(23307/50000)⟩,
   ⟨1,4,true,(192837/500000)⟩, ⟨2,2,true,(254417/500000)⟩]

def state6 : Box := [((132681/1000000),(23307/50000)), ((53613/500000),(201211/500000)), ((254417/500000),(807971/1000000)), ((620683/1000000),(907/1000)), ((192837/500000),(313287/500000)), ((668291/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((538811/1000000),(50491/62500)), ((70773/500000),(475579/1000000)), ((2157/12500),(41249/100000)), ((129721/250000),(425787/500000)), ((21269/25000),(1)), ((422881/1000000),(354599/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨3,2,false,(807899/1000000)⟩, ⟨4,5,true,(71049/100000)⟩,
   ⟨4,12,true,(428901/500000)⟩, ⟨4,13,true,(429741/1000000)⟩,
   ⟨6,4,false,(616757/1000000)⟩, ⟨7,9,true,(70799/500000)⟩,
   ⟨8,3,true,(631393/1000000)⟩, ⟨8,8,false,(402569/500000)⟩]

def state7 : Box := [((132681/1000000),(23307/50000)), ((53613/500000),(201211/500000)), ((254417/500000),(807899/1000000)), ((631393/1000000),(907/1000)), ((192837/500000),(616757/1000000)), ((71049/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((538811/1000000),(402569/500000)), ((70799/500000),(475579/1000000)), ((2157/12500),(41249/100000)), ((129721/250000),(425787/500000)), ((428901/500000),(1)), ((429741/1000000),(354599/500000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨8,13,false,(176337/250000)⟩, ⟨9,11,false,(212303/250000)⟩,
   ⟨10,10,true,(172857/1000000)⟩, ⟨13,10,false,(6286/15625)⟩,
   ⟨13,11,true,(526551/1000000)⟩, ⟨15,8,true,(543261/1000000)⟩,
   ⟨20,9,false,(236097/500000)⟩]

def state8 : Box := [((132681/1000000),(23307/50000)), ((53613/500000),(201211/500000)), ((254417/500000),(807899/1000000)), ((631393/1000000),(907/1000)), ((192837/500000),(616757/1000000)), ((71049/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((543261/1000000),(402569/500000)), ((70799/500000),(236097/500000)), ((172857/1000000),(6286/15625)), ((526551/1000000),(212303/250000)), ((428901/500000),(1)), ((429741/1000000),(176337/250000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage0.Coordinates
