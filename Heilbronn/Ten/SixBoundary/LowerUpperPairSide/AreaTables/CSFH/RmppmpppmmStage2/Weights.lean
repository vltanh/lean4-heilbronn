module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage2
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for CS_FH/rmppmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage2.Weights

open IntervalCertificate Cover SignTrace
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((341743/500000),[]), ((-1),[0])]

theorem factor0_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor0.eval phys := by
  unfold factor0
  have hb : physical a h b c e f X 0 ≤ (341743/500000) := by
    have h := (hbox 0).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor1 : Polynomial := [((201211/500000),[]), ((-1),[1])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : physical a h b c e f X 1 ≤ (201211/500000) := by
    have h := (hbox 1).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((-30621/250000),[]), ((1),[13])]

theorem factor2_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  have hb : (30621/250000) ≤ physical a h b c e f X 13 := by
    have h := (hbox 13).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor3 : Polynomial := [((-11943/50000),[]), ((1),[0])]

theorem factor3_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb : (11943/50000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor4 : Polynomial := [((1),[]), ((-1),[12])]

theorem factor4_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  have hb : physical a h b c e f X 12 ≤ (1) := by
    have h := (hbox 12).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor5 : Polynomial := [((-148243/250000),[]), ((1),[4])]

theorem factor5_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb : (148243/250000) ≤ physical a h b c e f X 4 := by
    have h := (hbox 4).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor6 : Polynomial := [((1),[]), ((-1),[5])]

theorem factor6_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  have hb : physical a h b c e f X 5 ≤ (1) := by
    have h := (hbox 5).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[1]), ((1),[4])]

theorem factor7_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor8 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor8_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor9 : Polynomial := [((66461/125000),[]), ((-1),[13])]

theorem factor9_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor9.eval phys := by
  unfold factor9
  have hb : physical a h b c e f X 13 ≤ (66461/125000) := by
    have h := (hbox 13).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor10 : Polynomial := [((-163613133/759281000),[]), ((-595667867/759281000),[2]), ((907/1000),[12])]

theorem factor10_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor10.eval phys := by
  unfold factor10
  have hbl : (122179/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (44073/50000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((759281/1000000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (30621/250000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor11 : Polynomial := [((907/1000),[]), ((-1),[3])]

theorem factor11_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor11.eval phys := by
  unfold factor11
  have hb : physical a h b c e f X 3 ≤ (907/1000) := by
    have h := (hbox 3).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor12 : Polynomial := [((-24437/200000),[]), ((1),[1])]

theorem factor12_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor12.eval phys := by
  unfold factor12
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (11943/50000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (122179/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (44073/50000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (44073/50000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (30621/250000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (308721/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
  have hr1' : (24437/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (38057/50000)) (by norm_num)
    (by linarith only [hr4,hr0]) hb.le hABH)
  have hr2' : c ≤ (55091/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (55091/62500) := hfc.trans hr2'
  have hr5' : (24497/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (759271/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1']

def factor13 : Polynomial := [((55091/62500),[]), ((-1),[4])]

theorem factor13_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor13.eval phys := by
  unfold factor13
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (11943/50000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (122179/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (44073/50000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (44073/50000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (30621/250000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (308721/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
  have hr1' : (24437/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (38057/50000)) (by norm_num)
    (by linarith only [hr4,hr0]) hb.le hABH)
  have hr2' : c ≤ (55091/62500) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (55091/62500) := hfc.trans hr2'
  have hr5' : (24497/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (759271/1000000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr3']

def factor14 : Polynomial := [((598299/1000000),[]), ((-1),[2]), ((1),[2, 11]), ((-1),[4, 11]), ((1),[10])]

theorem factor14_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),false,(598299/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-93/1000),[]), ((-1),[2, 9]), ((1),[2, 13]), ((-1),[8, 13]), ((1),[9, 12])]

theorem factor15_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-93/1000),[]), ((1),[2]), ((-1),[2, 9]), ((1),[4, 9]), ((-1),[8])]

theorem factor16_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-145933/500000),[]), ((-1),[2, 11]), ((1),[2, 13]), ((-1),[10, 13]), ((1),[11, 12])]

theorem factor17_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(145933/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-122731/1000000),[]), ((-1),[2]), ((1),[2, 13]), ((-1),[4, 13]), ((1),[12])]

theorem factor18_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(122731/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-93/1000),[]), ((1),[2, 9]), ((-1),[2, 11]), ((1),[8, 11]), ((-1),[9, 10])]

theorem factor19_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((907/1000),[]), ((-1),[2, 3]), ((1),[2, 5]), ((-1),[5])]

theorem factor20_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-93/1000),[]), ((1),[4, 5]), ((-1),[4, 11]), ((-1),[5, 10]), ((1),[10])]

theorem factor21_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-140671/200000),[]), ((1),[2]), ((-1),[2, 5]), ((1),[4, 5])]

theorem factor22_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(140671/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-93/1000),[]), ((1),[3, 10]), ((1),[5]), ((-1),[5, 10]), ((-1),[11])]

theorem factor23_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-80059/500000),[]), ((-1),[2, 5]), ((1),[2, 11]), ((1),[5, 10])]

theorem factor24_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(80059/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[4, 5]), ((-1),[5])]

theorem factor25_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((23947/50000),[]), ((1),[0, 1]), ((-1),[0, 8]), ((-1),[1, 9])]

theorem factor26_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),false,(23947/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((-125401/1000000),[]), ((-1),[3, 8]), ((1),[3, 12]), ((1),[8, 13]), ((1),[9]), ((-1),[9, 12]), ((-1),[13])]

theorem factor27_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(125401/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((-113179/500000),[]), ((1),[0]), ((-1),[0, 8]), ((1),[3, 8]), ((-1),[9])]

theorem factor28_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(113179/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-93/1000),[]), ((-1),[1, 9]), ((1),[1, 13]), ((-1),[8, 13]), ((1),[9, 12])]

theorem factor29_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((-134201/1000000),[]), ((-1),[2, 5]), ((1),[2, 9]), ((1),[5, 8])]

theorem factor30_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(134201/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((218093/500000),[]), ((-1),[3, 8]), ((1),[3, 10]), ((1),[8, 11]), ((1),[9]), ((-1),[9, 10]), ((-1),[11])]

theorem factor31_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),false,(218093/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-93341/1000000),[]), ((1),[2, 3]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[9])]

theorem factor32_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93341/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-103513/1000000),[]), ((-1),[5, 8]), ((1),[5, 10]), ((1),[8, 11]), ((-1),[9, 10])]

theorem factor33_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(103513/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((-394307/1000000),[]), ((1),[3, 8]), ((1),[5]), ((-1),[5, 8]), ((-1),[9])]

theorem factor34_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(394307/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((412357/1000000),[]), ((1),[4, 9]), ((-1),[4, 11]), ((-1),[8]), ((1),[8, 11]), ((-1),[9, 10]), ((1),[10])]

theorem factor35_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),false,(412357/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((-105881/1000000),[]), ((-1),[8, 11]), ((1),[8, 13]), ((1),[9, 10]), ((-1),[9, 12]), ((-1),[10, 13]), ((1),[11, 12])]

theorem factor36_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(105881/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((-31659/250000),[]), ((1),[4, 9]), ((-1),[4, 13]), ((-1),[8]), ((1),[8, 13]), ((-1),[9, 12]), ((1),[12])]

theorem factor37_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(31659/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((259478966783/500000000000),[]), ((1),[0, 1]), ((-1),[0, 2])]

theorem factor38_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),false,(259478966783/500000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((193358237727/250000000000),[]), ((-1),[0]), ((1),[0, 1]), ((-1),[1, 3])]

theorem factor39_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),false,(193358237727/250000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((-146957/1000000),[]), ((-1),[5, 8]), ((1),[5, 12]), ((1),[8, 13]), ((-1),[9, 12])]

theorem factor40_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor40.eval phys := by
  unfold factor40
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(146957/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor41 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[1, 5])]

theorem factor41_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor42 : Polynomial := [((-463639/1000000),[]), ((1),[0]), ((-1),[0, 2]), ((1),[2, 3])]

theorem factor42_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(463639/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor43 : Polynomial := [((-311943/1000000),[]), ((-1),[0]), ((1),[5])]

theorem factor43_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor43.eval phys := by
  unfold factor43
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(311943/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor44 : Polynomial := [((22012616261/25000000000),[]), ((-1),[0]), ((1),[0, 4]), ((-1),[3, 4])]

theorem factor44_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor44.eval phys := by
  unfold factor44
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(2987383739/25000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor45 : Polynomial := [((-93/1000),[]), ((1),[5, 10]), ((-1),[5, 12]), ((-1),[10, 13]), ((1),[11, 12])]

theorem factor45_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor45.eval phys := by
  unfold factor45
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor46 : Polynomial := [((312921/500000),[]), ((-1),[4, 5]), ((1),[4, 13]), ((1),[5, 12]), ((-1),[12])]

theorem factor46_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor46.eval phys := by
  unfold factor46
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(312921/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor47 : Polynomial := [((-125943/1000000),[]), ((-1),[0]), ((1),[0, 10]), ((-1),[3, 10]), ((1),[11])]

theorem factor47_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor47.eval phys := by
  unfold factor47
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(125943/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor48 : Polynomial := [((-93/1000),[]), ((-1),[0, 4]), ((1),[0, 10]), ((1),[4, 11]), ((-1),[10])]

theorem factor48_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor48.eval phys := by
  unfold factor48
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor49 : Polynomial := [((-279/1000),[]), ((-1),[0, 4]), ((1),[4, 5])]

theorem factor49_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor49.eval phys := by
  unfold factor49
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor50 : Polynomial := [((-23759/100000),[]), ((1),[0, 4]), ((-1),[0, 8]), ((-1),[4, 9]), ((1),[8])]

theorem factor50_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor50.eval phys := by
  unfold factor50
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(23759/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor51 : Polynomial := [((-398637/1000000),[]), ((1),[3, 12]), ((1),[5]), ((-1),[5, 12]), ((-1),[13])]

theorem factor51_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor51.eval phys := by
  unfold factor51
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(398637/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor52 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[3, 10]), ((1),[4, 11]), ((-1),[10]), ((-1),[11])]

theorem factor52_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor52.eval phys := by
  unfold factor52
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor53 : Polynomial := [((-125639/500000),[]), ((-1),[0, 12]), ((1),[5, 12])]

theorem factor53_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor53.eval phys := by
  unfold factor53
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(125639/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor54 : Polynomial := [((-8729/31250),[]), ((-1),[1, 3]), ((1),[2, 3])]

theorem factor54_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor54.eval phys := by
  unfold factor54
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(8729/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor55 : Polynomial := [((-93/1000),[]), ((-1),[0, 8]), ((1),[0, 12]), ((1),[8, 13]), ((-1),[9, 12])]

theorem factor55_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor55.eval phys := by
  unfold factor55
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor56 : Polynomial := [((-308721/500000),[]), ((1),[1, 3]), ((-1),[1, 5]), ((1),[5])]

theorem factor56_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor56.eval phys := by
  unfold factor56
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),true,(308721/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor57 : Polynomial := [((-371227/1000000),[]), ((1),[4, 5]), ((-1),[4, 9]), ((-1),[5, 8]), ((1),[8])]

theorem factor57_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor57.eval phys := by
  unfold factor57
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(371227/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor58 : Polynomial := [((-93/1000),[]), ((-1),[2, 3]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[13])]

theorem factor58_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor58.eval phys := by
  unfold factor58
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor59 : Polynomial := [((877257/1000000),[]), ((-1),[2]), ((1),[2, 3]), ((-1),[3, 4])]

theorem factor59_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor59.eval phys := by
  unfold factor59
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(122743/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor60 : Polynomial := [((-99537/500000),[]), ((1),[4, 11]), ((-1),[4, 13]), ((-1),[10]), ((1),[10, 13]), ((-1),[11, 12]), ((1),[12])]

theorem factor60_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor60.eval phys := by
  unfold factor60
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(99537/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor61 : Polynomial := [((877257/1000000),[]), ((-1),[2]), ((1),[2, 5]), ((-1),[4, 5])]

theorem factor61_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor61.eval phys := by
  unfold factor61
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(877257/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor62 : Polynomial := [((-13759/40000),[]), ((1),[2]), ((-1),[2, 11]), ((1),[4, 11]), ((-1),[10])]

theorem factor62_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor62.eval phys := by
  unfold factor62
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(13759/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor63 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[3, 12]), ((1),[4, 13]), ((-1),[12]), ((-1),[13])]

theorem factor63_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor63.eval phys := by
  unfold factor63
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor64 : Polynomial := [((-187079/500000),[]), ((-1),[2, 5]), ((1),[2, 13]), ((1),[5, 12])]

theorem factor64_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor64.eval phys := by
  unfold factor64
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(187079/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor65 : Polynomial := [((220141/500000),[]), ((1),[2, 5]), ((-1),[2, 11]), ((-1),[5, 10])]

theorem factor65_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor65.eval phys := by
  unfold factor65
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(220141/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor66 : Polynomial := [((219921/500000),[]), ((-1),[4, 11]), ((1),[4, 13]), ((1),[10]), ((-1),[10, 13]), ((1),[11, 12]), ((-1),[12])]

theorem factor66_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor66.eval phys := by
  unfold factor66
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),false,(219921/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor67 : Polynomial := [((-192537/500000),[]), ((1),[4, 5]), ((-1),[4, 13]), ((-1),[5, 12]), ((1),[12])]

theorem factor67_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor67.eval phys := by
  unfold factor67
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(192537/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor68 : Polynomial := [((1),[]), ((1),[2, 5]), ((-1),[2, 13]), ((-1),[4, 5]), ((1),[4, 13]), ((-1),[12])]

theorem factor68_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor68.eval phys := by
  unfold factor68
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor69 : Polynomial := [((-1),[0, 2]), ((1),[0, 4]), ((1),[2, 5]), ((-1),[4, 5])]

theorem factor69_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor69.eval phys := by
  unfold factor69
  have hc := S.contact_orders.2.2.2
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor70 : Polynomial := [((-1),[2, 3]), ((1),[2, 5]), ((1),[3, 4]), ((-1),[4, 5])]

theorem factor70_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor70.eval phys := by
  unfold factor70
  have hc := S.central_quad_ceilings.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor71 : Polynomial := [((-140671/200000),[]), ((1),[2, 3]), ((-1),[2, 5]), ((1),[5])]

theorem factor71_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor71.eval phys := by
  unfold factor71
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(140671/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor72 : Polynomial := [((188871/500000),[]), ((1),[3, 8]), ((-1),[3, 12]), ((-1),[8, 13]), ((-1),[9]), ((1),[9, 12]), ((1),[13])]

theorem factor72_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor72.eval phys := by
  unfold factor72
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),false,(188871/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor73 : Polynomial := [((142163/250000),[]), ((-1),[0]), ((1),[0, 8]), ((-1),[3, 8]), ((1),[9])]

theorem factor73_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor73.eval phys := by
  unfold factor73
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),false,(142163/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor74 : Polynomial := [((362783/1000000),[]), ((-1),[2, 3]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[9])]

theorem factor74_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor74.eval phys := by
  unfold factor74
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),false,(362783/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor75 : Polynomial := [((277439/1000000),[]), ((1),[5, 8]), ((-1),[5, 10]), ((-1),[8, 11]), ((1),[9, 10])]

theorem factor75_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor75.eval phys := by
  unfold factor75
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),false,(277439/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor76 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[0, 2])]

theorem factor76_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor76.eval phys := by
  unfold factor76
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor77 : Polynomial := [((349471/1000000),[]), ((1),[5, 8]), ((-1),[5, 12]), ((-1),[8, 13]), ((1),[9, 12])]

theorem factor77_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor77.eval phys := by
  unfold factor77
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),false,(349471/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor78 : Polynomial := [((38057/50000),[]), ((1),[0]), ((-1),[5])]

theorem factor78_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor78.eval phys := by
  unfold factor78
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),false,(38057/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor79 : Polynomial := [((-57918565713/125000000000),[]), ((1),[0]), ((-1),[0, 4]), ((1),[3, 4])]

theorem factor79_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor79.eval phys := by
  unfold factor79
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),false,(67081434287/125000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor80 : Polynomial := [((1677286161/2500000000),[]), ((1),[0, 4]), ((-1),[4, 5])]

theorem factor80_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor80.eval phys := by
  unfold factor80
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),false,(1677286161/2500000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor81 : Polynomial := [((38057/50000),[]), ((1),[0, 12]), ((-1),[5, 12])]

theorem factor81_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor81.eval phys := by
  unfold factor81
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),false,(38057/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor82 : Polynomial := [((317287/1000000),[]), ((1),[2, 3]), ((-1),[2, 13]), ((-1),[3, 12]), ((1),[13])]

theorem factor82_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor82.eval phys := by
  unfold factor82
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),false,(317287/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor83 : Polynomial := [((1),[4, 5]), ((-1),[4, 11]), ((-1),[5, 10]), ((1),[10])]

theorem factor83_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor83.eval phys := by
  unfold factor83
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor84 : Polynomial := [((-140671/200000),[]), ((1),[2]), ((-1),[2, 3]), ((1),[3, 4])]

theorem factor84_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor84.eval phys := by
  unfold factor84
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(59329/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor85 : Polynomial := [((74184254543/125000000000),[]), ((1),[0, 2]), ((-1),[0, 12]), ((-1),[2, 13])]

theorem factor85_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor85.eval phys := by
  unfold factor85
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),false,(74184254543/125000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor86 : Polynomial := [((-338511/1000000),[]), ((1),[0, 4]), ((-1),[0, 12]), ((-1),[4, 13]), ((1),[12])]

theorem factor86_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor86.eval phys := by
  unfold factor86
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(338511/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor87 : Polynomial := [((-93/1000),[]), ((-1),[0, 10]), ((1),[5, 10])]

theorem factor87_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor87.eval phys := by
  unfold factor87
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor88 : Polynomial := [((-1),[1, 3]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[9])]

theorem factor88_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor88.eval phys := by
  unfold factor88
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor89 : Polynomial := [((-93/1000),[]), ((-1),[1, 3]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[9])]

theorem factor89_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor89.eval phys := by
  unfold factor89
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor90 : Polynomial := [((1),[5, 10]), ((-1),[5, 12]), ((-1),[10, 13]), ((1),[11, 12])]

theorem factor90_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor90.eval phys := by
  unfold factor90
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62, factor63, factor64, factor65, factor66, factor67, factor68, factor69, factor70, factor71, factor72, factor73, factor74, factor75, factor76, factor77, factor78, factor79, factor80, factor81, factor82, factor83, factor84, factor85, factor86, factor87, factor88, factor89, factor90]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60, .physical 61, .physical 62, .physical 63, .physical 64, .physical 65, .physical 66, .physical 67, .physical 68, .physical 69, .physical 70, .physical 71, .physical 72, .physical 73, .physical 74, .physical 75, .physical 76, .physical 77, .physical 78, .physical 79, .physical 80, .physical 81, .physical 82, .physical 83, .physical 84, .physical 85, .physical 86, .physical 87, .physical 88, .physical 89, .physical 90],
  [(9500000000000,[0, 1]), (1250000000000,[1, 2]), (20250000000000,[3, 4]), (8500000000000,[5, 6]),
   (34750000000000,[6, 4]), (8000000000000,[7, 6]), (4250000000000,[8]), (19000000000000,[8, 9]),
   (17000000000000,[10, 0]), (500000000000,[10, 11]), (15750000000000,[12, 11]), (2250000000000,[13, 11]),
   (250000000000000,[14, 15]), (250000000000000,[16, 17]), (250000000000000,[18, 19]), (154250000000000,[20, 21]),
   (154250000000000,[22, 23]), (154250000000000,[24, 25]), (10000000000000,[26, 27]), (10000000000000,[28, 29]),
   (146000000000000,[30, 31]), (146000000000000,[32, 33]), (146000000000000,[19, 34]), (188500000000000,[15, 35]),
   (188500000000000,[16, 36]), (188500000000000,[19, 37]), (13500000000000,[27, 38]), (13500000000000,[15, 39]),
   (244750000000000,[40, 39]), (244750000000000,[27, 41]), (13500000000000,[29, 42]), (244750000000000,[29, 43]),
   (177750000000000,[33, 44]), (180500000000000,[45, 44]), (180500000000000,[46, 47]), (177750000000000,[34, 48]),
   (177750000000000,[31, 49]), (177750000000000,[23, 50]), (180500000000000,[51, 48]), (180500000000000,[52, 53]),
   (13500000000000,[54, 55]), (244750000000000,[56, 55]), (73250000000000,[57, 58]), (29750000000000,[21, 58]),
   (216500000000000,[45, 59]), (246500000000000,[60, 20]), (73250000000000,[27, 61]), (73250000000000,[51, 16]),
   (216500000000000,[23, 18]), (246500000000000,[51, 62]), (73250000000000,[63, 30]), (246500000000000,[52, 64]),
   (216500000000000,[63, 65]), (137750000000000,[66, 30]), (137750000000000,[21, 15]), (137750000000000,[67, 19]),
   (86500000000000,[68]), (16250000000000,[69]), (56000000000000,[70]), (14020500000,[62]),
   (65360662742,[15]), (133875228750000,[16]), (134500000000,[18]), (269166401500000,[19]),
   (83009000000,[71]), (172750000000,[21]), (90373250000,[61]), (306545392750000,[23]),
   (39250000000,[65]), (198201500000,[25]), (4010000000,[26]), (42657353141,[72]),
   (70000000000,[73]), (86120755750000,[29]), (40858500000,[30]), (185596000000,[31]),
   (137102000000,[74]), (131915615710,[75]), (108750000000,[34]), (30500000000,[35]),
   (30500000000,[36]), (30500000000,[37]), (57086500000,[76]), (223225750000,[39]),
   (47714734733,[77]), (191894750000,[41]), (5500000000,[42]), (238250000000,[78]),
   (64064250000,[79]), (330892770095580,[45]), (171961500000,[46]), (35519000000,[47]),
   (29292047750000,[48]), (32061500000,[80]), (30750000000,[50]), (138587500000,[51]),
   (190335626000000,[52]), (213500000000,[81]), (5500000000,[54]), (173639857500000,[55]),
   (261750000000,[56]), (62250000000,[57]), (40872250000,[82]), (250000000000,[58, 83]),
   (23250000000,[21]), (115500000000,[84]), (61687750000,[66]), (9170250000,[63]),
   (174500000000,[64]), (250000000000,[85]), (250000000000,[86]), (250000000000,[87]),
   (10000000000000,[55, 88]), (930000000000,[89]), (137750000000000,[16, 90]), (12810750000000,[45])]⟩

theorem combination_checked : combination.check factors box = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  apply Combination.false_of_check hbox ?_ combination_checked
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
   factor33_nonneg S hbox hs,
   factor34_nonneg S hbox hs,
   factor35_nonneg S hbox hs,
   factor36_nonneg S hbox hs,
   factor37_nonneg S hbox hs,
   factor38_nonneg S hbox hs,
   factor39_nonneg S hbox hs,
   factor40_nonneg S hbox hs,
   factor41_nonneg S hbox hs,
   factor42_nonneg S hbox hs,
   factor43_nonneg S hbox hs,
   factor44_nonneg S hbox hs,
   factor45_nonneg S hbox hs,
   factor46_nonneg S hbox hs,
   factor47_nonneg S hbox hs,
   factor48_nonneg S hbox hs,
   factor49_nonneg S hbox hs,
   factor50_nonneg S hbox hs,
   factor51_nonneg S hbox hs,
   factor52_nonneg S hbox hs,
   factor53_nonneg S hbox hs,
   factor54_nonneg S hbox hs,
   factor55_nonneg S hbox hs,
   factor56_nonneg S hbox hs,
   factor57_nonneg S hbox hs,
   factor58_nonneg S hbox hs,
   factor59_nonneg S hbox hs,
   factor60_nonneg S hbox hs,
   factor61_nonneg S hbox hs,
   factor62_nonneg S hbox hs,
   factor63_nonneg S hbox hs,
   factor64_nonneg S hbox hs,
   factor65_nonneg S hbox hs,
   factor66_nonneg S hbox hs,
   factor67_nonneg S hbox hs,
   factor68_nonneg S hbox hs,
   factor69_nonneg S hbox hs,
   factor70_nonneg S hbox hs,
   factor71_nonneg S hbox hs,
   factor72_nonneg S hbox hs,
   factor73_nonneg S hbox hs,
   factor74_nonneg S hbox hs,
   factor75_nonneg S hbox hs,
   factor76_nonneg S hbox hs,
   factor77_nonneg S hbox hs,
   factor78_nonneg S hbox hs,
   factor79_nonneg S hbox hs,
   factor80_nonneg S hbox hs,
   factor81_nonneg S hbox hs,
   factor82_nonneg S hbox hs,
   factor83_nonneg S hbox hs,
   factor84_nonneg S hbox hs,
   factor85_nonneg S hbox hs,
   factor86_nonneg S hbox hs,
   factor87_nonneg S hbox hs,
   factor88_nonneg S hbox hs,
   factor89_nonneg S hbox hs,
   factor90_nonneg S hbox hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage2.Weights
