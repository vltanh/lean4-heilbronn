module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! The coordinate refinements following EF_HA/rmmmpmmmp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0]), ((145433/500000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),false,(145433/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4]), ((130039/500000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),false,(130039/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[5]), ((-1),[0]), ((-471717/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(471717/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[2]), ((-1),[1]), ((-5449/15625),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(5449/15625)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((130039/500000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(369961/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((325067/500000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(325067/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((71693/100000),[]), ((1),[3, 12])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(28307/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((325067/500000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(174933/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((907/1000),[]), ((1),[3, 8])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-333827/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(333827/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((649217/1000000),[]), ((1),[3, 10])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(350783/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-23863/125000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(23863/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((8733/31250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),false,(8733/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-44817/125000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(44817/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[0]), ((-63281/500000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31051/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (117393/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (861941/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (97591/200000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (181019/200000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (124621/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (210739/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (791987/1000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(174933/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (174933/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr4' : h ≤ (868033/1000000) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (124907/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (186137/250000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (124907/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (186137/250000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (125147/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (371563/500000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr2' : c ≤ (860587/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'' : (63227/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (9193/12500)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (63227/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (9193/12500)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (3919/31250) ≤ b := le_trans (by norm_num) (refine_floor (upper := (741579/1000000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr2'' : c ≤ (860263/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0''' : (25311/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (146971/200000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (25311/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (146971/200000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (5017/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (370739/500000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr2''' : c ≤ (430121/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'''' : (63281/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (734817/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (63281/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (734817/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (62713/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (741471/1000000)) (by norm_num)
    (by linarith only [hr4',hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (10753/12500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0'''']

def factor23 : Polynomial := [((1),[1]), ((-62713/500000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31051/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (117393/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (861941/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (97591/200000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (181019/200000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (124621/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (210739/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (791987/1000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(174933/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (174933/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr4' : h ≤ (868033/1000000) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (124907/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (186137/250000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (124907/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (186137/250000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (125147/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (371563/500000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr2' : c ≤ (860587/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'' : (63227/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (9193/12500)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (63227/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (9193/12500)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (3919/31250) ≤ b := le_trans (by norm_num) (refine_floor (upper := (741579/1000000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr2'' : c ≤ (860263/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0''' : (25311/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (146971/200000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (25311/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (146971/200000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (5017/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (370739/500000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr2''' : c ≤ (430121/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'''' : (63281/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (734817/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (63281/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (734817/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (62713/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (741471/1000000)) (by norm_num)
    (by linarith only [hr4',hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (10753/12500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1'''']

def factor24 : Polynomial := [((-1),[2]), ((10753/12500),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31051/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (117393/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (861941/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (97591/200000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (181019/200000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (124621/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (210739/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (791987/1000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(174933/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (174933/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr4' : h ≤ (868033/1000000) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (124907/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (186137/250000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (124907/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (186137/250000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (125147/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (371563/500000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr2' : c ≤ (860587/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'' : (63227/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (9193/12500)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (63227/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (9193/12500)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (3919/31250) ≤ b := le_trans (by norm_num) (refine_floor (upper := (741579/1000000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr2'' : c ≤ (860263/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0''' : (25311/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (146971/200000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (25311/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (146971/200000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (5017/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (370739/500000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr2''' : c ≤ (430121/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'''' : (63281/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (734817/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (63281/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (734817/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (62713/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (741471/1000000)) (by norm_num)
    (by linarith only [hr4',hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (10753/12500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr2'''']

def factor25 : Polynomial := [((1),[13]), ((-63281/500000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31051/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (117393/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (861941/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (97591/200000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (181019/200000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (124621/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (210739/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (791987/1000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (3,4,5),true,(174933/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (174933/500000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr4' : h ≤ (868033/1000000) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (124907/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (186137/250000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr5' : (124907/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (186137/250000)) (by norm_num)
    (by linarith only [hr2,hr1]) hk hBCS)
  have hr1' : (125147/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (371563/500000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr2' : c ≤ (860587/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'' : (63227/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (9193/12500)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5'' : (63227/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (9193/12500)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (3919/31250) ≤ b := le_trans (by norm_num) (refine_floor (upper := (741579/1000000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr2'' : c ≤ (860263/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0''' : (25311/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (146971/200000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5''' : (25311/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (146971/200000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (5017/40000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (370739/500000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr2''' : c ≤ (430121/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr0'''' : (63281/500000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (734817/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5'''' : (63281/500000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (734817/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (62713/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (741471/1000000)) (by norm_num)
    (by linarith only [hr4',hr0'''']) hb.le hABH)
  have hr2'''' : c ≤ (10753/12500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'''' hc.le (by norm_num) hCES).trans (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr5'''']

def factor26 : Polynomial := [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1]), ((-584951/1000000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(584951/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[8, 11]), ((-1),[3, 8]), ((-1),[11]), ((-1),[9, 10]), ((1),[9]), ((1),[3, 10]), ((-2187/20000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(2187/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,8) true hs (by decide) (by decide +kernel)] at hb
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
  [⟨0,0,true,(124907/1000000)⟩, ⟨1,0,false,(136747/500000)⟩,
   ⟨2,1,false,(4903/15625)⟩, ⟨3,1,true,(59601/500000)⟩,
   ⟨4,5,true,(37289/62500)⟩, ⟨5,4,true,(59601/500000)⟩,
   ⟨6,13,true,(31303/250000)⟩, ⟨7,2,true,(233969/500000)⟩]

def state0 : Box := [((124907/1000000),(136747/500000)), ((59601/500000),(4903/15625)), ((233969/500000),(861941/1000000)), ((210739/500000),(791987/1000000)), ((59601/500000),(97591/200000)), ((37289/62500),(181019/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((113503/250000),(907/1000)), ((263367/500000),(859643/1000000)), ((210393/1000000),(19869/31250)), ((71197/200000),(665459/1000000)), ((71/100),(1)), ((31303/250000),(272113/500000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨8,4,false,(90689/200000)⟩, ⟨9,2,false,(860523/1000000)⟩,
   ⟨10,3,false,(710977/1000000)⟩, ⟨11,13,false,(242379/500000)⟩,
   ⟨12,5,false,(839837/1000000)⟩, ⟨13,9,false,(103693/125000)⟩,
   ⟨14,8,true,(58367/125000)⟩, ⟨15,11,false,(615461/1000000)⟩]

def state1 : Box := [((124907/1000000),(136747/500000)), ((59601/500000),(4903/15625)), ((233969/500000),(860523/1000000)), ((210739/500000),(710977/1000000)), ((59601/500000),(90689/200000)), ((37289/62500),(839837/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((58367/125000),(907/1000)), ((263367/500000),(103693/125000)), ((210393/1000000),(19869/31250)), ((71197/200000),(615461/1000000)), ((71/100),(1)), ((31303/250000),(242379/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨16,11,true,(378207/1000000)⟩, ⟨17,10,false,(119619/200000)⟩,
   ⟨18,9,true,(265383/500000)⟩, ⟨19,10,true,(106101/500000)⟩,
   ⟨20,8,true,(238869/500000)⟩, ⟨21,3,true,(52793/125000)⟩,
   ⟨22,0,true,(63281/500000)⟩, ⟨23,1,true,(62713/500000)⟩]

def state2 : Box := [((63281/500000),(136747/500000)), ((62713/500000),(4903/15625)), ((233969/500000),(860523/1000000)), ((52793/125000),(710977/1000000)), ((59601/500000),(90689/200000)), ((37289/62500),(839837/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((238869/500000),(907/1000)), ((265383/500000),(103693/125000)), ((106101/500000),(119619/200000)), ((378207/1000000),(615461/1000000)), ((71/100),(1)), ((31303/250000),(242379/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨24,2,false,(10753/12500)⟩, ⟨25,13,true,(63281/500000)⟩,
   ⟨1,0,false,(272011/1000000)⟩, ⟨2,1,false,(78179/250000)⟩,
   ⟨3,1,true,(8149/62500)⟩, ⟨4,5,true,(598279/1000000)⟩,
   ⟨5,4,true,(8149/62500)⟩, ⟨6,13,true,(63711/500000)⟩]

def state3 : Box := [((63281/500000),(272011/1000000)), ((8149/62500),(78179/250000)), ((233969/500000),(10753/12500)), ((52793/125000),(710977/1000000)), ((8149/62500),(90689/200000)), ((598279/1000000),(839837/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((238869/500000),(907/1000)), ((265383/500000),(103693/125000)), ((106101/500000),(119619/200000)), ((378207/1000000),(615461/1000000)), ((71/100),(1)), ((63711/500000),(242379/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨7,2,true,(5989/12500)⟩, ⟨26,12,true,(143067/200000)⟩,
   ⟨8,4,false,(218733/500000)⟩, ⟨9,2,false,(105079/125000)⟩,
   ⟨10,3,false,(706509/1000000)⟩, ⟨11,13,false,(477071/1000000)⟩,
   ⟨12,5,false,(10341/12500)⟩, ⟨13,9,false,(406833/500000)⟩]

def state4 : Box := [((63281/500000),(272011/1000000)), ((8149/62500),(78179/250000)), ((5989/12500),(105079/125000)), ((52793/125000),(706509/1000000)), ((8149/62500),(218733/500000)), ((598279/1000000),(10341/12500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((238869/500000),(907/1000)), ((265383/500000),(406833/500000)), ((106101/500000),(119619/200000)), ((378207/1000000),(615461/1000000)), ((143067/200000),(1)), ((63711/500000),(477071/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨15,11,false,(9496/15625)⟩, ⟨27,9,true,(33243/62500)⟩,
   ⟨16,11,true,(380231/1000000)⟩, ⟨17,10,false,(73203/125000)⟩,
   ⟨19,10,true,(27923/125000)⟩, ⟨20,8,true,(12223/25000)⟩,
   ⟨21,3,true,(17111/40000)⟩, ⟨0,0,true,(6547/50000)⟩]

def state5 : Box := [((6547/50000),(272011/1000000)), ((8149/62500),(78179/250000)), ((5989/12500),(105079/125000)), ((17111/40000),(706509/1000000)), ((8149/62500),(218733/500000)), ((598279/1000000),(10341/12500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((12223/25000),(907/1000)), ((33243/62500),(406833/500000)), ((27923/125000),(73203/125000)), ((380231/1000000),(9496/15625)), ((143067/200000),(1)), ((63711/500000),(477071/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨1,0,false,(270339/1000000)⟩, ⟨2,1,false,(30813/100000)⟩,
   ⟨3,1,true,(26711/200000)⟩, ⟨4,5,true,(602657/1000000)⟩,
   ⟨5,4,true,(26711/200000)⟩, ⟨6,13,true,(131527/1000000)⟩,
   ⟨7,2,true,(482291/1000000)⟩, ⟨26,12,true,(359253/500000)⟩]

def state6 : Box := [((6547/50000),(270339/1000000)), ((26711/200000),(30813/100000)), ((482291/1000000),(105079/125000)), ((17111/40000),(706509/1000000)), ((26711/200000),(218733/500000)), ((602657/1000000),(10341/12500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((12223/25000),(907/1000)), ((33243/62500),(406833/500000)), ((27923/125000),(73203/125000)), ((380231/1000000),(9496/15625)), ((359253/500000),(1)), ((131527/1000000),(477071/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨8,4,false,(17173/40000)⟩, ⟨9,2,false,(52391/62500)⟩,
   ⟨10,3,false,(350549/500000)⟩, ⟨11,13,false,(29469/62500)⟩,
   ⟨12,5,false,(408709/500000)⟩, ⟨13,9,false,(402911/500000)⟩,
   ⟨15,11,false,(29591/50000)⟩, ⟨27,9,true,(53729/100000)⟩]

def state7 : Box := [((6547/50000),(270339/1000000)), ((26711/200000),(30813/100000)), ((482291/1000000),(52391/62500)), ((17111/40000),(350549/500000)), ((26711/200000),(17173/40000)), ((602657/1000000),(408709/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((12223/25000),(907/1000)), ((53729/100000),(402911/500000)), ((27923/125000),(73203/125000)), ((380231/1000000),(29591/50000)), ((359253/500000),(1)), ((131527/1000000),(29469/62500))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨16,11,true,(48519/125000)⟩, ⟨17,10,false,(572151/1000000)⟩,
   ⟨19,10,true,(45311/200000)⟩, ⟨20,8,true,(492091/1000000)⟩,
   ⟨21,3,true,(21467/50000)⟩]

def state8 : Box := [((6547/50000),(270339/1000000)), ((26711/200000),(30813/100000)), ((482291/1000000),(52391/62500)), ((21467/50000),(350549/500000)), ((26711/200000),(17173/40000)), ((602657/1000000),(408709/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((492091/1000000),(907/1000)), ((53729/100000),(402911/500000)), ((45311/200000),(572151/1000000)), ((48519/125000),(29591/50000)), ((359253/500000),(1)), ((131527/1000000),(29469/62500))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage1.Coordinates
