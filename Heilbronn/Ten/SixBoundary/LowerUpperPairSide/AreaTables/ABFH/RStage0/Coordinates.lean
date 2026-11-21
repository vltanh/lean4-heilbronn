module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_FH/r-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage0.Coordinates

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
  have he := signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor1 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor3 : Polynomial := [((1),[4, 5]), ((-1),[1, 5]), ((1),[1]), ((-347/500),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor4 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor5 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-279/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor7 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor8 : Polynomial := [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1]), ((-123287/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(123287/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((-4791/40000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(4791/40000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-178527/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(178527/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor11 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor12 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[1]), ((-21139/200000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := S.contact_band_bounds (eLo := (3720/8963)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor14 : Polynomial := [((881577/1000000),[]), ((-1),[2])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := S.contact_band_bounds (eLo := (3720/8963)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor15 : Polynomial := [((881577/1000000),[]), ((-1),[4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := S.contact_band_bounds (eLo := (3720/8963)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.2.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor16 : Polynomial := [((1),[12]), ((-71/100),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := S.right_abscissa
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((907/1000),[12]), ((-5096263391/6452372000),[2]), ((-1356108609/6452372000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hbl : (930/8963) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (814/907) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((6452372/8129441) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (756038013/6452372000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor18 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor19 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor20 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor21 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-279/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor22 : Polynomial := [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor23 : Polynomial := [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10]), ((-279/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor24 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor25 : Polynomial := [((1),[2, 5]), ((-1),[1, 5]), ((-1),[2, 3]), ((1),[1, 3])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hc := S.contact_orders.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc ⊢
  linarith only [hc]

def factor26 : Polynomial := [((1613093/2240750),[12]), ((-1613093/2240750),[2]), ((93/1000),[1]), ((-93/1000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hbl : (930/8963) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (814/907) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((6452372/8129441) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (756038013/6452372000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).2
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor27 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-93/1000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor28 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor29 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((267057/500000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),false,(267057/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor30 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((267057/500000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),false,(267057/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]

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
   factor30_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,false,(220707/250000)⟩, ⟨0,1,true,(52671/500000)⟩,
   ⟨1,4,true,(52671/500000)⟩, ⟨2,1,false,(774921/1000000)⟩,
   ⟨2,13,true,(58703/500000)⟩, ⟨3,4,true,(579949/1000000)⟩,
   ⟨4,2,false,(441109/500000)⟩, ⟨4,12,true,(277913/500000)⟩]

def state0 : Box := [((843510/7199441),(220707/250000)), ((52671/500000),(774921/1000000)), ((93/250),(441109/500000)), ((3720/8963),(907/1000)), ((579949/1000000),(907/1000)), ((3720/8963),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((669548013/6355931000),(907/1000)), ((756038013/6452372000),(907/1000)), ((277913/500000),(1)), ((58703/500000),(119149/157000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,9,true,(11971/100000)⟩, ⟨6,9,false,(848801/1000000)⟩,
   ⟨7,11,true,(11971/100000)⟩, ⟨8,8,false,(763743/1000000)⟩,
   ⟨9,10,false,(387471/500000)⟩, ⟨10,8,false,(362363/500000)⟩,
   ⟨11,2,true,(579949/1000000)⟩, ⟨11,4,false,(441109/500000)⟩]

def state1 : Box := [((843510/7199441),(220707/250000)), ((52671/500000),(774921/1000000)), ((579949/1000000),(441109/500000)), ((3720/8963),(907/1000)), ((579949/1000000),(441109/500000)), ((3720/8963),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((669548013/6355931000),(362363/500000)), ((11971/100000),(848801/1000000)), ((669548013/6355931000),(387471/500000)), ((11971/100000),(907/1000)), ((277913/500000),(1)), ((58703/500000),(119149/157000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨12,1,false,(589857/1000000)⟩, ⟨12,3,true,(415801/1000000)⟩,
   ⟨13,1,true,(21139/200000)⟩, ⟨14,2,false,(881577/1000000)⟩,
   ⟨15,4,false,(881577/1000000)⟩, ⟨16,12,true,(71/100)⟩,
   ⟨17,12,true,(736749/1000000)⟩, ⟨18,0,true,(119863/1000000)⟩]

def state2 : Box := [((119863/1000000),(220707/250000)), ((21139/200000),(589857/1000000)), ((579949/1000000),(881577/1000000)), ((415801/1000000),(907/1000)), ((579949/1000000),(881577/1000000)), ((3720/8963),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((669548013/6355931000),(362363/500000)), ((11971/100000),(848801/1000000)), ((669548013/6355931000),(387471/500000)), ((11971/100000),(907/1000)), ((736749/1000000),(1)), ((58703/500000),(119149/157000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨0,0,false,(168467/200000)⟩, ⟨2,13,true,(119863/1000000)⟩,
   ⟨3,4,true,(347/500)⟩, ⟨4,12,true,(147599/200000)⟩,
   ⟨4,13,false,(685599/1000000)⟩, ⟨5,9,true,(119863/1000000)⟩,
   ⟨6,9,false,(341761/500000)⟩, ⟨19,8,true,(21133/200000)⟩]

def state3 : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((579949/1000000),(881577/1000000)), ((415801/1000000),(907/1000)), ((347/500),(881577/1000000)), ((3720/8963),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(362363/500000)), ((119863/1000000),(341761/500000)), ((669548013/6355931000),(387471/500000)), ((11971/100000),(907/1000)), ((147599/200000),(1)), ((119863/1000000),(685599/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨7,11,true,(119863/1000000)⟩, ⟨20,10,true,(21133/200000)⟩,
   ⟨21,11,true,(36213/250000)⟩, ⟨22,10,false,(379669/500000)⟩,
   ⟨8,8,false,(41623/62500)⟩, ⟨9,10,false,(734673/1000000)⟩,
   ⟨23,11,true,(256351/1000000)⟩, ⟨24,5,true,(415801/1000000)⟩]

def state4 : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((579949/1000000),(881577/1000000)), ((415801/1000000),(907/1000)), ((347/500),(881577/1000000)), ((415801/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(41623/62500)), ((119863/1000000),(341761/500000)), ((21133/200000),(734673/1000000)), ((256351/1000000),(907/1000)), ((147599/200000),(1)), ((119863/1000000),(685599/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨11,2,true,(347/500)⟩, ⟨12,3,true,(83193/200000)⟩,
   ⟨25,5,true,(83193/200000)⟩, ⟨26,12,true,(93373/125000)⟩,
   ⟨17,12,true,(418033/500000)⟩, ⟨4,3,true,(52973/125000)⟩,
   ⟨4,12,true,(418487/500000)⟩, ⟨4,13,false,(603079/1000000)⟩]

def state5 : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(41623/62500)), ((119863/1000000),(341761/500000)), ((21133/200000),(734673/1000000)), ((256351/1000000),(907/1000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨27,9,true,(150807/1000000)⟩, ⟨28,11,false,(900223/1000000)⟩,
   ⟨21,11,true,(34341/100000)⟩, ⟨9,10,false,(91587/125000)⟩,
   ⟨29,8,true,(79943/500000)⟩, ⟨30,10,true,(79943/500000)⟩,
   ⟨24,5,true,(52973/125000)⟩]

def state6 : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79943/500000),(41623/62500)), ((150807/1000000),(341761/500000)), ((79943/500000),(91587/125000)), ((34341/100000),(900223/1000000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state6.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  exact refineBox_sound h5 hf cuts6_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RStage0.Coordinates
