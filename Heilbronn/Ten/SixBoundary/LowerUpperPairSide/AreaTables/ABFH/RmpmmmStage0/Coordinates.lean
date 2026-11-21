module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_FH/rmpmmm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-347/500),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor1 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor2 : Polynomial := [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12]), ((112711/250000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),false,(112711/250000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-356899/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(356899/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor4 : Polynomial := [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12]), ((-736733/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(736733/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor5 : Polynomial := [((350831/500000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(149169/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor7 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor8 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((359481/500000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(359481/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((359481/500000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(140519/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor10 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-306609/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(306609/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor11 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor12 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-189099/500000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(189099/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-1901/20000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(1901/20000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor14 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-327933/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(327933/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor15 : Polynomial := [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1]), ((-8389/50000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(8389/50000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((-40017/250000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(40017/250000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor17 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((433181/1000000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),false,(433181/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor18 : Polynomial := [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8]), ((-59489/500000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(59489/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor19 : Polynomial := [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10]), ((-364137/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),true,(364137/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor20 : Polynomial := [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor21 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor22 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor23 : Polynomial := [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8]), ((-314797/1000000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(314797/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor24 : Polynomial := [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12]), ((-358837/1000000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(358837/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor25 : Polynomial := [((1),[3]), ((-1),[0])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hae]

def factor26 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor27 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((907/1000),[12]), ((-305362487/387941000),[2]), ((-82578513/387941000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hbl : (21139/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (881577/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((387941/500000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (119863/1000000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor29 : Polynomial := [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor30 : Polynomial := [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10]), ((-93/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor31 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-56169/500000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(56169/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor32 : Polynomial := [((1),[4, 5]), ((-1),[4, 9]), ((1),[8]), ((-1),[0, 8]), ((-449/1000),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hc := S.domain.quad_checked hs (q := (0,7,4,5)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]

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
   factor32_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(89249/250000)⟩, ⟨0,4,true,(713493/1000000)⟩,
   ⟨1,1,true,(144633/1000000)⟩, ⟨1,5,true,(514661/1000000)⟩,
   ⟨2,13,false,(115217/200000)⟩, ⟨3,13,false,(550101/1000000)⟩,
   ⟨4,13,false,(250677/1000000)⟩, ⟨5,3,false,(168013/200000)⟩]

def state0 : Box := [((89249/250000),(168467/200000)), ((144633/1000000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(168013/200000)), ((713493/1000000),(881577/1000000)), ((514661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(250677/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,1,false,(255291/500000)⟩, ⟨6,13,true,(31549/250000)⟩,
   ⟨7,2,false,(217431/250000)⟩, ⟨7,3,true,(430117/1000000)⟩,
   ⟨7,12,true,(850673/1000000)⟩, ⟨8,3,false,(809043/1000000)⟩,
   ⟨9,3,false,(801001/1000000)⟩, ⟨10,9,false,(163051/250000)⟩]

def state1 : Box := [((89249/250000),(168467/200000)), ((144633/1000000),(255291/500000)), ((347/500),(217431/250000)), ((430117/1000000),(801001/1000000)), ((713493/1000000),(881577/1000000)), ((514661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(163051/250000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((850673/1000000),(1)), ((31549/250000),(250677/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨11,9,true,(32339/200000)⟩, ⟨12,10,true,(29063/100000)⟩,
   ⟨13,11,false,(446091/500000)⟩, ⟨14,11,true,(108551/250000)⟩,
   ⟨15,8,false,(584767/1000000)⟩, ⟨16,10,false,(68151/100000)⟩,
   ⟨17,8,true,(26397/100000)⟩, ⟨18,9,true,(227627/1000000)⟩]

def state2 : Box := [((89249/250000),(168467/200000)), ((144633/1000000),(255291/500000)), ((347/500),(217431/250000)), ((430117/1000000),(801001/1000000)), ((713493/1000000),(881577/1000000)), ((514661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((26397/100000),(584767/1000000)), ((227627/1000000),(163051/250000)), ((29063/100000),(68151/100000)), ((108551/250000),(446091/500000)), ((850673/1000000),(1)), ((31549/250000),(250677/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,11,true,(495937/1000000)⟩, ⟨20,11,false,(215647/250000)⟩,
   ⟨21,11,true,(550043/1000000)⟩, ⟨22,9,true,(61533/200000)⟩,
   ⟨23,9,false,(294917/500000)⟩, ⟨24,11,true,(27927/50000)⟩,
   ⟨25,0,false,(801001/1000000)⟩, ⟨26,2,true,(713493/1000000)⟩]

def state3 : Box := [((89249/250000),(801001/1000000)), ((144633/1000000),(255291/500000)), ((713493/1000000),(217431/250000)), ((430117/1000000),(801001/1000000)), ((713493/1000000),(881577/1000000)), ((514661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((26397/100000),(584767/1000000)), ((61533/200000),(294917/500000)), ((29063/100000),(68151/100000)), ((27927/50000),(215647/250000)), ((850673/1000000),(1)), ((31549/250000),(250677/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨26,4,false,(217431/250000)⟩, ⟨27,3,true,(434901/1000000)⟩,
   ⟨28,12,true,(853891/1000000)⟩, ⟨0,0,true,(510711/1000000)⟩,
   ⟨0,4,true,(739567/1000000)⟩, ⟨1,1,true,(190071/1000000)⟩,
   ⟨1,5,true,(86607/125000)⟩, ⟨4,13,false,(226203/1000000)⟩]

def state4 : Box := [((510711/1000000),(801001/1000000)), ((190071/1000000),(255291/500000)), ((713493/1000000),(217431/250000)), ((434901/1000000),(801001/1000000)), ((739567/1000000),(217431/250000)), ((86607/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((26397/100000),(584767/1000000)), ((61533/200000),(294917/500000)), ((29063/100000),(68151/100000)), ((27927/50000),(215647/250000)), ((853891/1000000),(1)), ((31549/250000),(226203/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨5,3,false,(96113/125000)⟩, ⟨6,1,false,(458589/1000000)⟩,
   ⟨6,13,true,(68417/500000)⟩, ⟨7,2,false,(170573/200000)⟩,
   ⟨7,3,true,(461433/1000000)⟩, ⟨7,12,true,(885431/1000000)⟩,
   ⟨8,3,false,(364723/500000)⟩, ⟨9,3,false,(182039/250000)⟩]

def state5 : Box := [((510711/1000000),(801001/1000000)), ((190071/1000000),(458589/1000000)), ((713493/1000000),(170573/200000)), ((461433/1000000),(182039/250000)), ((739567/1000000),(217431/250000)), ((86607/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((26397/100000),(584767/1000000)), ((61533/200000),(294917/500000)), ((29063/100000),(68151/100000)), ((27927/50000),(215647/250000)), ((885431/1000000),(1)), ((68417/500000),(226203/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨12,10,true,(424567/1000000)⟩, ⟨29,8,false,(542539/1000000)⟩,
   ⟨30,10,false,(335229/500000)⟩, ⟨15,8,false,(533311/1000000)⟩,
   ⟨16,10,false,(326581/500000)⟩, ⟨17,8,true,(144167/500000)⟩,
   ⟨31,11,true,(295431/500000)⟩, ⟨20,11,false,(425501/500000)⟩]

def state6 : Box := [((510711/1000000),(801001/1000000)), ((190071/1000000),(458589/1000000)), ((713493/1000000),(170573/200000)), ((461433/1000000),(182039/250000)), ((739567/1000000),(217431/250000)), ((86607/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((144167/500000),(533311/1000000)), ((61533/200000),(294917/500000)), ((424567/1000000),(326581/500000)), ((295431/500000),(425501/500000)), ((885431/1000000),(1)), ((68417/500000),(226203/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨21,11,true,(634699/1000000)⟩, ⟨22,9,true,(390551/1000000)⟩,
   ⟨23,9,false,(140269/250000)⟩, ⟨25,0,false,(182039/250000)⟩,
   ⟨25,3,true,(510711/1000000)⟩, ⟨26,2,true,(739567/1000000)⟩,
   ⟨26,4,false,(170573/200000)⟩, ⟨0,0,true,(597071/1000000)⟩]

def state7 : Box := [((597071/1000000),(182039/250000)), ((190071/1000000),(458589/1000000)), ((739567/1000000),(170573/200000)), ((510711/1000000),(182039/250000)), ((739567/1000000),(170573/200000)), ((86607/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((144167/500000),(533311/1000000)), ((390551/1000000),(140269/250000)), ((424567/1000000),(326581/500000)), ((634699/1000000),(425501/500000)), ((885431/1000000),(1)), ((68417/500000),(226203/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨0,1,true,(268467/1000000)⟩, ⟨0,4,true,(390943/500000)⟩,
   ⟨1,5,true,(399933/500000)⟩, ⟨4,13,false,(2571/12500)⟩,
   ⟨6,1,false,(400707/1000000)⟩, ⟨6,13,true,(79569/500000)⟩,
   ⟨7,2,false,(836561/1000000)⟩, ⟨7,3,true,(103247/200000)⟩]

def state8 : Box := [((597071/1000000),(182039/250000)), ((268467/1000000),(400707/1000000)), ((739567/1000000),(836561/1000000)), ((103247/200000),(182039/250000)), ((390943/500000),(170573/200000)), ((399933/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((144167/500000),(533311/1000000)), ((390551/1000000),(140269/250000)), ((424567/1000000),(326581/500000)), ((634699/1000000),(425501/500000)), ((885431/1000000),(1)), ((79569/500000),(2571/12500))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨7,12,true,(231051/250000)⟩, ⟨8,3,false,(175789/250000)⟩,
   ⟨11,8,true,(337057/1000000)⟩, ⟨12,10,true,(112947/250000)⟩,
   ⟨29,8,false,(59669/125000)⟩, ⟨29,10,true,(469919/1000000)⟩,
   ⟨30,10,false,(608463/1000000)⟩, ⟨31,11,true,(660223/1000000)⟩]

def state9 : Box := [((597071/1000000),(182039/250000)), ((268467/1000000),(400707/1000000)), ((739567/1000000),(836561/1000000)), ((103247/200000),(175789/250000)), ((390943/500000),(170573/200000)), ((399933/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((337057/1000000),(59669/125000)), ((390551/1000000),(140269/250000)), ((469919/1000000),(608463/1000000)), ((660223/1000000),(425501/500000)), ((231051/250000),(1)), ((79569/500000),(2571/12500))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨20,11,false,(410381/500000)⟩, ⟨21,3,false,(136273/200000)⟩,
   ⟨21,11,true,(720287/1000000)⟩, ⟨22,9,true,(94301/200000)⟩,
   ⟨23,0,true,(318997/500000)⟩, ⟨23,8,true,(176403/500000)⟩,
   ⟨23,9,false,(511203/1000000)⟩, ⟨25,0,false,(136273/200000)⟩]

def state10 : Box := [((318997/500000),(136273/200000)), ((268467/1000000),(400707/1000000)), ((739567/1000000),(836561/1000000)), ((103247/200000),(136273/200000)), ((390943/500000),(170573/200000)), ((399933/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176403/500000),(59669/125000)), ((94301/200000),(511203/1000000)), ((469919/1000000),(608463/1000000)), ((720287/1000000),(410381/500000)), ((231051/250000),(1)), ((79569/500000),(2571/12500))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut :=
  [⟨25,3,true,(318997/500000)⟩, ⟨26,2,true,(390943/500000)⟩,
   ⟨26,4,false,(836561/1000000)⟩, ⟨32,5,true,(801661/1000000)⟩]

def state11 : Box := [((318997/500000),(136273/200000)), ((268467/1000000),(400707/1000000)), ((390943/500000),(836561/1000000)), ((318997/500000),(136273/200000)), ((390943/500000),(836561/1000000)), ((801661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176403/500000),(59669/125000)), ((94301/200000),(511203/1000000)), ((469919/1000000),(608463/1000000)), ((720287/1000000),(410381/500000)), ((231051/250000),(1)), ((79569/500000),(2571/12500))]

theorem cuts11_checked : refineBox factors state10 cuts11 = some state11 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state11.Holds phys := by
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
  have h10 := refineBox_sound h9 hf cuts10_checked
  exact refineBox_sound h10 hf cuts11_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmmStage0.Coordinates
