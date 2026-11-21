module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage2
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for BC_FH/rmpppmmmpHH. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage2.Weights

open IntervalCertificate Cover SignTrace
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor0_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor0.eval phys := by
  unfold factor0
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor1 : Polynomial := [((-106473/370861),[]), ((1000000/370861),[1])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : (106473/1000000) ≤ physical a h b c e f X 1 := by
    have h := (hbox 1).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((-36763/9973),[]), ((500000/89757),[2])]

theorem factor2_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  have hb : (330867/500000) ≤ physical a h b c e f X 2 := by
    have h := (hbox 2).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor3 : Polynomial := [((-36763/9973),[]), ((500000/89757),[4])]

theorem factor3_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb : (330867/500000) ≤ physical a h b c e f X 4 := by
    have h := (hbox 4).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor4 : Polynomial := [((-321391/362729),[]), ((1000000/362729),[8])]

theorem factor4_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  have hb : (321391/1000000) ≤ physical a h b c e f X 8 := by
    have h := (hbox 8).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor5 : Polynomial := [((628295/190664),[]), ((-125000/23833),[10])]

theorem factor5_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb : physical a h b c e f X 10 ≤ (125659/200000) := by
    have h := (hbox 10).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor6 : Polynomial := [((-26619/250000),[]), ((1),[1])]

theorem factor6_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (12657/100000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (106473/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (26289/31250) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (26289/31250) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (12657/100000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (85301/200000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (712369/1000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
  have hr1' : (26619/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (87343/100000)) (by norm_num)
    (by linarith only [hr4,hr0]) hb.le hABH)
  have hr2' : c ≤ (841243/1000000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (841243/1000000) := hfc.trans hr2'
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1']

def factor7 : Polynomial := [((200000/29523),[]), ((-200000/29523),[12])]

theorem factor7_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  have hb : physical a h b c e f X 12 ≤ (1) := by
    have h := (hbox 12).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor8 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[0, 2])]

theorem factor8_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((444725/98979),[]), ((-500000/98979),[11])]

theorem factor9_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor9.eval phys := by
  unfold factor9
  have hb : physical a h b c e f X 11 ≤ (17789/20000) := by
    have h := (hbox 11).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor10 : Polynomial := [((-93/1000),[]), ((1),[0]), ((-1),[0, 8]), ((1),[3, 8]), ((-1),[9])]

theorem factor10_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-63285/206299),[]), ((500000/206299),[0])]

theorem factor11_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor11.eval phys := by
  unfold factor11
  have hb : (12657/100000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor12 : Polynomial := [((477334/370861),[]), ((-1000000/370861),[1])]

theorem factor12_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor12.eval phys := by
  unfold factor12
  have hb : physical a h b c e f X 1 ≤ (238667/500000) := by
    have h := (hbox 1).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor13 : Polynomial := [((712369/285864),[]), ((-125000/35733),[3])]

theorem factor13_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor13.eval phys := by
  unfold factor13
  have hb : physical a h b c e f X 3 ≤ (712369/1000000) := by
    have h := (hbox 3).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor14 : Polynomial := [((2000000/466451),[]), ((-2000000/466451),[5])]

theorem factor14_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor14.eval phys := by
  unfold factor14
  have hb : physical a h b c e f X 5 ≤ (1) := by
    have h := (hbox 5).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor15 : Polynomial := [((-345746/98979),[]), ((500000/98979),[11])]

theorem factor15_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor15.eval phys := by
  unfold factor15
  have hb : (172873/250000) ≤ physical a h b c e f X 11 := by
    have h := (hbox 11).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor16 : Polynomial := [((-126570/269233),[]), ((1000000/269233),[13])]

theorem factor16_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor16.eval phys := by
  unfold factor16
  have hb : (12657/100000) ≤ physical a h b c e f X 13 := by
    have h := (hbox 13).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor17 : Polynomial := [((-93/1000),[]), ((-1),[0, 4]), ((1),[0, 10]), ((1),[4, 11]), ((-1),[10])]

theorem factor17_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((46736/9973),[]), ((-500000/89757),[2])]

theorem factor18_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor18.eval phys := by
  unfold factor18
  have hb : physical a h b c e f X 2 ≤ (26289/31250) := by
    have h := (hbox 2).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor19 : Polynomial := [((46736/9973),[]), ((-500000/89757),[4])]

theorem factor19_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor19.eval phys := by
  unfold factor19
  have hb : physical a h b c e f X 4 ≤ (26289/31250) := by
    have h := (hbox 4).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor20 : Polynomial := [((-219570/345089),[]), ((1000000/345089),[9])]

theorem factor20_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor20.eval phys := by
  unfold factor20
  have hb : (21957/100000) ≤ physical a h b c e f X 9 := by
    have h := (hbox 9).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor21 : Polynomial := [((-170477/29523),[]), ((200000/29523),[12])]

theorem factor21_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor21.eval phys := by
  unfold factor21
  have hb : (170477/200000) ≤ physical a h b c e f X 12 := by
    have h := (hbox 12).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor22 : Polynomial := [((395803/269233),[]), ((-1000000/269233),[13])]

theorem factor22_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor22.eval phys := by
  unfold factor22
  have hb : physical a h b c e f X 13 ≤ (395803/1000000) := by
    have h := (hbox 13).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor23 : Polynomial := [((-93/1000),[]), ((-1),[1, 13]), ((1),[2, 13])]

theorem factor23_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((269584/206299),[]), ((-500000/206299),[0])]

theorem factor24_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor24.eval phys := by
  unfold factor24
  have hb : physical a h b c e f X 0 ≤ (16849/31250) := by
    have h := (hbox 0).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor25 : Polynomial := [((-1533549/466451),[]), ((2000000/466451),[5])]

theorem factor25_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor25.eval phys := by
  unfold factor25
  have hb : (1533549/2000000) ≤ physical a h b c e f X 5 := by
    have h := (hbox 5).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor26 : Polynomial := [((684120/362729),[]), ((-1000000/362729),[8])]

theorem factor26_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor26.eval phys := by
  unfold factor26
  have hb : physical a h b c e f X 8 ≤ (17103/25000) := by
    have h := (hbox 8).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor27 : Polynomial := [((564659/345089),[]), ((-1000000/345089),[9])]

theorem factor27_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor27.eval phys := by
  unfold factor27
  have hb : physical a h b c e f X 9 ≤ (564659/1000000) := by
    have h := (hbox 9).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor28 : Polynomial := [((-437631/190664),[]), ((125000/23833),[10])]

theorem factor28_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor28.eval phys := by
  unfold factor28
  have hb : (437631/1000000) ≤ physical a h b c e f X 10 := by
    have h := (hbox 10).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor29 : Polynomial := [((-93/1000),[]), ((1),[1, 3]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[9])]

theorem factor29_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((-93/1000),[]), ((-1),[1]), ((1),[1, 9]), ((-1),[4, 9]), ((1),[8])]

theorem factor30_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((-93/1000),[]), ((-1),[2, 3]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[13])]

theorem factor31_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-93/1000),[]), ((-1),[2, 5]), ((1),[2, 9]), ((1),[5, 8])]

theorem factor32_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-426505/285864),[]), ((125000/35733),[3])]

theorem factor33_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor33.eval phys := by
  unfold factor33
  have hb : (85301/200000) ≤ physical a h b c e f X 3 := by
    have h := (hbox 3).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor34 : Polynomial := [((-149369/500000),[]), ((-1),[2, 5]), ((1),[2, 13]), ((1),[5, 12])]

theorem factor34_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(149369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((-93/1000),[]), ((-1),[2, 9]), ((1),[2, 11]), ((-1),[8, 11]), ((1),[9, 10])]

theorem factor35_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((-719551406569/1000000000000),[]), ((1),[3, 4]), ((-1),[3, 10]), ((-1),[4, 11]), ((1),[10]), ((1),[11])]

theorem factor36_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),false,(280448593431/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[3, 12]), ((1),[4, 13]), ((-1),[12]), ((-1),[13])]

theorem factor37_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((-93/1000),[]), ((-1),[3, 10]), ((-1),[5]), ((1),[5, 10]), ((1),[11])]

theorem factor38_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((-93/1000),[]), ((1),[4, 5]), ((-1),[4, 11]), ((-1),[5, 10]), ((1),[10])]

theorem factor39_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((350631/500000),[]), ((-1),[4, 5]), ((1),[4, 13]), ((1),[5, 12]), ((-1),[12])]

theorem factor40_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor40.eval phys := by
  unfold factor40
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(350631/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor41 : Polynomial := [((-93/1000),[]), ((-1),[5, 8]), ((1),[5, 12]), ((1),[8, 13]), ((-1),[9, 12])]

theorem factor41_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor42 : Polynomial := [((1),[]), ((1),[2, 5]), ((-1),[2, 13]), ((-1),[4, 5]), ((1),[4, 13]), ((-1),[12])]

theorem factor42_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor42.eval phys := by
  unfold factor42
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor43 : Polynomial := [((-1),[0, 2]), ((1),[0, 4]), ((1),[2, 5]), ((-1),[4, 5])]

theorem factor43_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor43.eval phys := by
  unfold factor43
  have hc := S.contact_orders.2.2.2
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor44 : Polynomial := [((-1),[2, 3]), ((1),[2, 5]), ((1),[3, 4]), ((-1),[4, 5])]

theorem factor44_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor44.eval phys := by
  unfold factor44
  have hc := S.central_quad_ceilings.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor45 : Polynomial := [((-1080383/500000000),[]), ((-16373/50000),[0]), ((-157/250),[0, 1]), ((93/1000),[0, 2]), ((47773/50000),[0, 8]), ((-231651/500000),[1, 3]), ((93/1000),[1, 5]), ((545651/500000),[1, 9]), ((3767/31250),[2, 3]), ((-19159/62500),[2, 9]), ((67921/500000),[3, 8]), ((3767/31250),[5]), ((-19159/62500),[5, 8]), ((-67921/500000),[9])]

theorem factor45_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor45.eval phys := by
  unfold factor45
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(19159/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(11723/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(3767/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor46 : Polynomial := [((432487401200799/3125000000000000),[]), ((-102869/500000),[0]), ((-130663/1000000),[0, 2]), ((-211131/500000),[0, 8]), ((157/250),[0, 12]), ((-45267/125000),[2, 3]), ((585799/1000000),[2, 9]), ((-93/1000),[2, 13]), ((-3229716377/3125000000),[3, 8]), ((2586785127/3125000000),[3, 12]), ((-45267/125000),[5]), ((585799/1000000),[5, 8]), ((-93/1000),[5, 12]), ((4549285127/3125000000),[8, 13]), ((3229716377/3125000000),[9]), ((-4549285127/3125000000),[9, 12]), ((-2586785127/3125000000),[13])]

theorem factor46_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor46.eval phys := by
  unfold factor46
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),false,(585799/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),false,(2296160127/3125000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(130663/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),false,(45267/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(149369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor47 : Polynomial := [((-1080383/500000000),[]), ((-16373/50000),[0]), ((-157/250),[0, 1]), ((93/1000),[0, 2]), ((47773/50000),[0, 8]), ((-231651/500000),[1, 3]), ((93/1000),[1, 5]), ((545651/500000),[1, 9]), ((3767/31250),[2, 3]), ((-19159/62500),[2, 9]), ((67921/500000),[3, 8]), ((3767/31250),[5]), ((-19159/62500),[5, 8]), ((-67921/500000),[9])]

theorem factor47_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor47.eval phys := by
  unfold factor47
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(19159/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(11723/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(3767/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor48 : Polynomial := [((-3719294624291/7812500000000),[]), ((-172821/1000000),[0]), ((93/500),[0, 2]), ((35845216479/62500000000),[0, 4]), ((-47470216479/62500000000),[0, 10]), ((96643/100000),[2]), ((-93/1000),[2, 3]), ((93/1000),[2, 5]), ((-115243/100000),[2, 11]), ((101101/250000),[3, 4]), ((-26289/31250),[3, 10]), ((-101101/250000),[4, 5]), ((24556658521/62500000000),[4, 11]), ((-357023/1000000),[5]), ((26289/31250),[5, 10]), ((-24556658521/62500000000),[10]), ((26289/31250),[11])]

theorem factor48_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor48.eval phys := by
  unfold factor48
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),false,(26289/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(172821/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),false,(87343/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(30032716479/62500000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),true,(101101/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor49 : Polynomial := [((-41770312448209/200000000000000),[]), ((-106891/1000000),[0]), ((93/500),[0, 1]), ((697352298487/1000000000000),[0, 4]), ((-883352298487/1000000000000),[0, 10]), ((96643/100000),[1]), ((-93/1000),[1, 3]), ((93/1000),[1, 5]), ((-115243/100000),[1, 11]), ((30251/200000),[3, 4]), ((-10524137243/15625000000),[3, 10]), ((-30251/200000),[4, 5]), ((269077701513/1000000000000),[4, 11]), ((-7943730993/15625000000),[5]), ((10524137243/15625000000),[5, 10]), ((-269077701513/1000000000000),[10]), ((10524137243/15625000000),[11])]

theorem factor49_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor49.eval phys := by
  unfold factor49
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),false,(10524137243/15625000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(106891/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),false,(87343/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),true,(604352298487/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(30251/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor50 : Polynomial := [((66999/125000000000),[]), ((17591/50000),[0, 2]), ((93/1000),[0, 4]), ((-26289/31250),[0, 8]), ((195801/1000000),[2]), ((-177319/1000000),[2, 5]), ((-185151/500000),[2, 9]), ((-267501/1000000),[4, 5]), ((185151/500000),[4, 9]), ((26289/31250),[5, 8]), ((-185151/500000),[8])]

theorem factor50_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor50.eval phys := by
  unfold factor50
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(195801/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(26289/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(17591/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor51 : Polynomial := [((-11237921667/500000000000),[]), ((93/1000),[0, 2]), ((6471/31250),[0, 4]), ((-703689/1000000),[0, 10]), ((92151/500000),[2]), ((93/1000),[2, 5]), ((-185151/500000),[2, 11]), ((-351117/1000000),[4, 5]), ((328347/1000000),[4, 11]), ((330867/500000),[5, 10]), ((-328347/1000000),[10])]

theorem factor51_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor51.eval phys := by
  unfold factor51
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),false,(403617/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(330867/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(703689/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor52 : Polynomial := [((-5710311071/100000000000),[]), ((-93/1000),[0, 2]), ((149369/500000),[0, 8]), ((-93/1000),[0, 12]), ((93/1000),[2]), ((-670527/1000000),[2, 5]), ((310933/250000),[2, 9]), ((-114641/200000),[2, 13]), ((-56369/500000),[4, 5]), ((149369/500000),[4, 9]), ((-93/1000),[4, 13]), ((16091/500000),[5, 8]), ((127669/200000),[5, 12]), ((-149369/500000),[8]), ((24231/20000),[8, 13]), ((-24231/20000),[9, 12]), ((93/1000),[12])]

theorem factor52_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor52.eval phys := by
  unfold factor52
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),false,(87343/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),false,(26289/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(56369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(149369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(202903/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor53 : Polynomial := [((-612561534968043/20000000000000000),[]), ((27951/200000),[0, 4]), ((93/1000),[0, 8]), ((-168297/500000),[0, 10]), ((-143641/1000000),[4, 5]), ((-10975434037/20000000000),[4, 9]), ((11053154037/20000000000),[4, 11]), ((93/1000),[5, 8]), ((1931/12500),[5, 10]), ((10975434037/20000000000),[8]), ((-14695434037/20000000000),[8, 11]), ((14695434037/20000000000),[9, 10]), ((-11053154037/20000000000),[10])]

theorem factor53_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor53.eval phys := by
  unfold factor53
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),false,(10975434037/20000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(103839/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(27951/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(143641/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor54 : Polynomial := [((221647556681617/1000000000000000),[]), ((-28619471021/62500000000),[1]), ((93/1000),[1, 3]), ((9313/25000),[1, 5]), ((-30032716479/62500000000),[1, 9]), ((94583/200000),[2]), ((-116781/125000),[2, 3]), ((-112741081439/200000000000),[2, 5]), ((299590681439/200000000000),[2, 9]), ((-93/1000),[3, 4]), ((119723/100000),[3, 8]), ((-9313/25000),[4, 5]), ((30032716479/62500000000),[4, 9]), ((131491/500000),[5]), ((60144681439/200000000000),[5, 8]), ((-30032716479/62500000000),[8]), ((-119723/100000),[9])]

theorem factor54_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor54.eval phys := by
  unfold factor54
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(30032716479/62500000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),false,(94583/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(177991/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),false,(131341081439/200000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),false,(9313/25000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),false,(26289/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor55 : Polynomial := [((9223827200677/20000000000000),[]), ((93/1000),[0]), ((93/1000),[0, 4]), ((-279/1000),[0, 10]), ((-10975434037/20000000000),[3, 4]), ((185151/500000),[3, 10]), ((2429654037/20000000000),[4, 5]), ((334289/1000000),[4, 11]), ((-5429394037/20000000000),[5]), ((242987/1000000),[5, 10]), ((-334289/1000000),[10]), ((-185151/500000),[11])]

theorem factor55_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor55.eval phys := by
  unfold factor55
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),false,(10975434037/20000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(334289/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor56 : Polynomial := [((148498690041407859/1000000000000000000),[]), ((-539649/1000000),[1]), ((-103839/1000000),[1, 5]), ((-254613/1000000),[1, 9]), ((397131/500000),[1, 11]), ((103839/1000000),[1, 13]), ((-197683/500000),[4, 5]), ((-1382318332819/1000000000000),[4, 9]), ((842669332819/1000000000000),[4, 11]), ((197683/500000),[4, 13]), ((106891/1000000),[5, 8]), ((93/1000),[5, 10]), ((149657/500000),[5, 12]), ((1382318332819/1000000000000),[8]), ((-1636931332819/1000000000000),[8, 11]), ((-106891/1000000),[8, 13]), ((1636931332819/1000000000000),[9, 10]), ((106891/1000000),[9, 12]), ((-842669332819/1000000000000),[10]), ((-93/1000),[10, 13]), ((93/1000),[11, 12]), ((-197683/500000),[12])]

theorem factor56_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor56.eval phys := by
  unfold factor56
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),false,(446649/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(103839/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,5,9),false,(935669332819/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),false,(197683/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(350631/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(106891/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor57 : Polynomial := [((459009076938307/500000000000000),[]), ((238383/1000000),[1]), ((-199908848799/500000000000),[1, 3]), ((-93/1000),[1, 5]), ((-12282651201/500000000000),[1, 9]), ((279/1000),[1, 13]), ((-1036949/1000000),[3, 4]), ((199908848799/500000000000),[3, 8]), ((50391/100000),[3, 12]), ((347039/1000000),[4, 5]), ((238383/1000000),[4, 9]), ((68991/100000),[4, 13]), ((-533039/1000000),[5]), ((93/1000),[5, 8]), ((93/500),[5, 12]), ((-238383/1000000),[8]), ((-279/1000),[8, 13]), ((-199908848799/500000000000),[9]), ((279/1000),[9, 12]), ((-68991/100000),[12]), ((-50391/100000),[13])]

theorem factor57_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor57.eval phys := by
  unfold factor57
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),false,(440039/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(199908848799/500000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(238383/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),false,(59691/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor58 : Polynomial := [((135350978931669/1000000000000000),[]), ((-93/1000),[2]), ((-93/1000),[2, 3]), ((-280448593431/1000000000000),[2, 5]), ((-10605588581/200000000000),[2, 9]), ((32467283521/62500000000),[2, 11]), ((-93/500),[3, 4]), ((93/1000),[3, 8]), ((11733/50000),[3, 10]), ((-5163/250000),[4, 5]), ((-93/1000),[4, 9]), ((51663/250000),[4, 11]), ((2433/50000),[5]), ((280448593431/1000000000000),[5, 8]), ((-3501/125000),[5, 10]), ((93/1000),[8]), ((-32467283521/62500000000),[8, 11]), ((-93/1000),[9]), ((32467283521/62500000000),[9, 10]), ((-51663/250000),[10]), ((-11733/50000),[11])]

theorem factor58_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor58.eval phys := by
  unfold factor58
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),false,(32467283521/62500000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(28413/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(7083/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),false,(280448593431/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor59 : Polynomial := [((-11202075751/250000000000),[]), ((93/1000),[0, 2]), ((-149369/500000),[0, 8]), ((93/1000),[0, 12]), ((93/1000),[2, 5]), ((-385979/500000),[2, 9]), ((292979/500000),[2, 13]), ((9703/62500),[5, 8]), ((-13551/100000),[5, 12]), ((-157117/250000),[8, 13]), ((157117/250000),[9, 12])]

theorem factor59_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor59.eval phys := by
  unfold factor59
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(13551/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(56369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),false,(292979/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor60 : Polynomial := [((-1094517/15625000),[]), ((93/500),[1, 3]), ((-93/1000),[1, 5]), ((93/1000),[1, 9]), ((-113183/200000),[1, 13]), ((-68991/100000),[2, 3]), ((31011/200000),[2, 5]), ((-31011/200000),[2, 9]), ((42793/40000),[2, 13]), ((93/1000),[3, 8]), ((50391/100000),[3, 12]), ((93/1000),[5]), ((6499/1000000),[5, 8]), ((-80777/500000),[5, 12]), ((-80777/500000),[8, 13]), ((-93/1000),[9]), ((80777/500000),[9, 12]), ((-50391/100000),[13])]

theorem factor60_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor60.eval phys := by
  unfold factor60
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(80777/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),false,(59691/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(31011/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),false,(94583/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor61 : Polynomial := [((368153456088109117/500000000000000000),[]), ((-93/1000),[2]), ((-147233/250000),[2, 3]), ((-20533/100000),[2, 5]), ((397131/500000),[2, 11]), ((93/1000),[2, 13]), ((-575427/1000000),[3, 4]), ((404951/1000000),[3, 10]), ((575427/1000000),[3, 12]), ((-460514723707/1000000000000),[4, 5]), ((721/1000),[4, 11]), ((221941723707/1000000000000),[4, 13]), ((-183981/1000000),[5]), ((389311/1000000),[5, 10]), ((460514723707/1000000000000),[5, 12]), ((-721/1000),[10]), ((721/1000),[10, 13]), ((-404951/1000000),[11]), ((-721/1000),[11, 12]), ((-221941723707/1000000000000),[12]), ((-575427/1000000),[13])]

theorem factor61_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor61.eval phys := by
  unfold factor61
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(11233/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),false,(296311/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(575427/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),false,(460514723707/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(350631/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor62 : Polynomial := [((4873556008671927/31250000000000000),[]), ((350631/500000),[0, 2]), ((102869/500000),[0, 4]), ((-350631/500000),[0, 8]), ((-11733/50000),[0, 12]), ((87343/100000),[2]), ((-87343/100000),[2, 5]), ((-4137/12500),[2, 9]), ((-185151/500000),[2, 13]), ((-35491785217/62500000000),[4, 5]), ((87343/100000),[4, 9]), ((22633160217/62500000000),[4, 13]), ((87343/100000),[5, 8]), ((37299410217/62500000000),[5, 12]), ((-87343/100000),[8]), ((185151/500000),[8, 13]), ((-185151/500000),[9, 12]), ((-22633160217/62500000000),[12])]

theorem factor62_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor62.eval phys := by
  unfold factor62
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(56369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(350631/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),false,(28445660217/62500000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),false,(87343/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(7083/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),false,(87343/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor63 : Polynomial := [((1100432468988459/2000000000000000),[]), ((-93/1000),[1]), ((-93/1000),[1, 3]), ((-93/1000),[1, 5]), ((279/1000),[1, 11]), ((-154131/250000),[3, 4]), ((1064465951289/2000000000000),[3, 10]), ((-80828298487/1000000000000),[4, 5]), ((604352298487/1000000000000),[4, 11]), ((-354582048711/2000000000000),[5]), ((140447729137/400000000000),[5, 10]), ((-604352298487/1000000000000),[10]), ((-1064465951289/2000000000000),[11])]

theorem factor63_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor63.eval phys := by
  unfold factor63
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(1064465951289/2000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),true,(604352298487/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),false,(154131/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor64 : Polynomial := [((-48286951383190937/500000000000000000),[]), ((-149369/500000),[1, 3]), ((93/1000),[1, 5]), ((444121/1000000),[1, 13]), ((5057/12500),[2, 3]), ((-523427223073/1000000000000),[2, 5]), ((-119515776927/1000000000000),[2, 13]), ((-99411/500000),[3, 12]), ((-93/1000),[5]), ((523427223073/1000000000000),[5, 12]), ((99411/500000),[13])]

theorem factor64_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor64.eval phys := by
  unfold factor64
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),false,(523427223073/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(149369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(238383/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,5,9),true,(5057/12500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor65 : Polynomial := [((14313093571455027/50000000000000000),[]), ((-350631/500000),[0, 1]), ((-96323361523/100000000000),[0, 4]), ((26289/31250),[0, 12]), ((-54247/100000),[1]), ((87343/100000),[1, 5]), ((185151/500000),[1, 13]), ((15467561523/100000000000),[4, 5]), ((33261/125000),[4, 13]), ((-102429/500000),[5, 12]), ((-33261/125000),[12])]

theorem factor65_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor65.eval phys := by
  unfold factor65
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),false,(87343/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),false,(26289/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(102429/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(350631/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(185151/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),false,(82324761523/100000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor66 : Polynomial := [((1100432468988459/2000000000000000),[]), ((-93/1000),[1]), ((-93/1000),[1, 3]), ((-93/1000),[1, 5]), ((279/1000),[1, 11]), ((-154131/250000),[3, 4]), ((1064465951289/2000000000000),[3, 10]), ((-80828298487/1000000000000),[4, 5]), ((604352298487/1000000000000),[4, 11]), ((-354582048711/2000000000000),[5]), ((140447729137/400000000000),[5, 10]), ((-604352298487/1000000000000),[10]), ((-1064465951289/2000000000000),[11])]

theorem factor66_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor66.eval phys := by
  unfold factor66
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),false,(154131/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),true,(604352298487/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(1064465951289/2000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor67 : Polynomial := [((-11202075751/250000000000),[]), ((93/1000),[0, 2]), ((-149369/500000),[0, 8]), ((93/1000),[0, 12]), ((93/1000),[2, 5]), ((-385979/500000),[2, 9]), ((292979/500000),[2, 13]), ((9703/62500),[5, 8]), ((-13551/100000),[5, 12]), ((-157117/250000),[8, 13]), ((157117/250000),[9, 12])]

theorem factor67_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor67.eval phys := by
  unfold factor67
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),false,(292979/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(56369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(13551/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor68 : Polynomial := [((-22867811512886153/500000000000000000),[]), ((-93/500),[1, 3]), ((-9869/500000),[1, 5]), ((102869/500000),[1, 9]), ((23679/125000),[1, 13]), ((195161/1000000),[2, 3]), ((93/1000),[2, 5]), ((-969375064537/1000000000000),[2, 9]), ((491782064537/1000000000000),[2, 13]), ((102869/500000),[3, 8]), ((-195161/1000000),[3, 12]), ((9869/500000),[5]), ((-93/1000),[5, 12]), ((-969375064537/1000000000000),[8, 13]), ((-102869/500000),[9]), ((969375064537/1000000000000),[9, 12]), ((195161/1000000),[13])]

theorem factor68_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor68.eval phys := by
  unfold factor68
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(56369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),false,(969375064537/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(23679/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),true,(195161/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(149369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor69 : Polynomial := [((-42520646558011297/500000000000000000),[]), ((150722151201/500000000000),[1, 3]), ((56369/500000),[1, 5]), ((-300091151201/500000000000),[1, 9]), ((93/1000),[1, 13]), ((93/1000),[2, 3]), ((-616427223073/1000000000000),[2, 5]), ((28194488039/25000000000),[2, 9]), ((-511352298487/1000000000000),[2, 13]), ((-300091151201/500000000000),[3, 8]), ((93/1000),[3, 12]), ((-56369/500000),[5]), ((-1854451/500000000000),[5, 8]), ((24657237279/40000000000),[5, 12]), ((563891615231/500000000000),[8, 13]), ((300091151201/500000000000),[9]), ((-563891615231/500000000000),[9, 12]), ((-93/1000),[13])]

theorem factor69_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor69.eval phys := by
  unfold factor69
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),false,(523427223073/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),false,(20937237279/40000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(56369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),true,(604352298487/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),false,(300091151201/500000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor70 : Polynomial := [((-5974353687/250000000000),[]), ((152183/500000),[0, 1]), ((-308027/1000000),[0, 2]), ((3661/1000000),[0, 4]), ((-177991/500000),[0, 8]), ((177991/500000),[0, 12]), ((-9869/500000),[1]), ((-26289/31250),[1, 9]), ((26289/31250),[1, 13]), ((23399/1000000),[2]), ((102429/500000),[2, 9]), ((-102429/500000),[2, 13]), ((-93/1000),[4, 9]), ((93/1000),[4, 13]), ((93/1000),[8]), ((-11669/31250),[8, 13]), ((11669/31250),[9, 12]), ((-93/1000),[12])]

theorem factor70_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor70.eval phys := by
  unfold factor70
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(47907/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(177991/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),false,(26289/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(116399/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(102429/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(56369/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor71 : Polynomial := [((1158675399769299/25000000000000000),[]), ((378791/1000000),[0]), ((7083/50000),[0, 1]), ((93/1000),[0, 2]), ((30331/250000),[0, 4]), ((-29391/40000),[0, 8]), ((249151/1000000),[1]), ((-7083/50000),[1, 3]), ((-101710381271/100000000000),[1, 9]), ((-26693/125000),[2]), ((-93/1000),[2, 3]), ((98149681271/100000000000),[2, 9]), ((-30331/250000),[3, 4]), ((29391/40000),[3, 8]), ((35607/1000000),[4, 9]), ((-35607/1000000),[8]), ((-29391/40000),[9])]

theorem factor71_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor71.eval phys := by
  unfold factor71
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(29391/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(7083/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(19159/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(342151/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(30331/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),false,(67495281271/100000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor72 : Polynomial := [((-7698832427433/125000000000000),[]), ((-93/500),[1, 3]), ((93/1000),[1, 5]), ((-93/1000),[1, 9]), ((4413/15625),[1, 13]), ((288161/1000000),[2, 3]), ((-523427223073/1000000000000),[2, 5]), ((523427223073/1000000000000),[2, 9]), ((-384593/1000000),[2, 13]), ((-93/1000),[3, 8]), ((-102161/1000000),[3, 12]), ((-93/1000),[5]), ((-1854451/500000000000),[5, 8]), ((20937237279/40000000000),[5, 12]), ((20937237279/40000000000),[8, 13]), ((93/1000),[9]), ((-20937237279/40000000000),[9, 12]), ((102161/1000000),[13])]

theorem factor72_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor72.eval phys := by
  unfold factor72
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),false,(20937237279/40000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),true,(195161/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),false,(523427223073/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(23679/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62, factor63, factor64, factor65, factor66, factor67, factor68, factor69, factor70, factor71, factor72]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60, .physical 61, .physical 62, .physical 63, .physical 64, .physical 65, .physical 66, .physical 67, .physical 68, .physical 69, .physical 70, .physical 71, .physical 72],
  [(1541,[0, 1]), (484,[0, 2]), (350,[0, 3]), (994,[0, 4]),
   (307,[0, 5]), (994,[6, 7]), (2865,[8, 9]), (9828,[10]),
   (2101,[10, 11]), (1792,[10, 12]), (6383,[10, 2]), (82,[10, 13]),
   (8697,[10, 3]), (3482,[10, 14]), (6275,[10, 5]), (5350,[10, 15]),
   (77,[10, 16]), (41806,[17]), (5274,[17, 11]), (14423,[17, 12]),
   (1161,[17, 18]), (4457,[17, 13]), (307,[17, 19]), (8434,[17, 14]),
   (480,[17, 4]), (5557,[17, 20]), (1461,[17, 5]), (2070,[17, 21]),
   (41,[17, 22]), (16038,[23]), (91,[23, 24]), (2000,[23, 1]),
   (666,[23, 18]), (1246,[23, 13]), (1522,[23, 19]), (391,[23, 25]),
   (212,[23, 26]), (449,[23, 27]), (1898,[23, 28]), (2581,[23, 9]),
   (157,[23, 16]), (2475,[29, 11]), (412,[29, 12]), (893,[29, 2]),
   (307,[29, 13]), (6996,[29, 3]), (2535,[29, 14]), (13894,[29, 5]),
   (123,[29, 9]), (1620,[29, 21]), (735,[29, 22]), (427,[30, 11]),
   (618,[30, 12]), (1551,[30, 18]), (460,[30, 13]), (463,[30, 19]),
   (316,[30, 25]), (5511,[30, 9]), (701,[30, 22]), (30047,[31]),
   (1008,[31, 12]), (862,[31, 2]), (475,[31, 13]), (2867,[31, 3]),
   (10068,[31, 4]), (1792,[31, 27]), (3174,[31, 28]), (2828,[31, 15]),
   (2098,[31, 16]), (24767,[32]), (237,[32, 24]), (13241,[32, 12]),
   (76,[32, 18]), (4887,[32, 33]), (1076,[32, 3]), (665,[32, 14]),
   (9872,[32, 5]), (4913,[32, 15]), (33,[32, 22]), (121,[34, 18]),
   (2331,[34, 19]), (24716,[35]), (10858,[35, 24]), (17673,[35, 12]),
   (1020,[35, 2]), (4780,[35, 33]), (5418,[35, 25]), (2472,[35, 22]),
   (11058,[36, 7]), (21766,[37]), (68,[37, 11]), (3144,[37, 12]),
   (7329,[37, 2]), (1874,[37, 3]), (6078,[37, 25]), (11116,[37, 4]),
   (3005,[37, 9]), (1509,[37, 16]), (6979,[38]), (3733,[38, 24]),
   (2496,[38, 12]), (10779,[38, 18]), (76,[38, 13]), (1749,[38, 3]),
   (5605,[38, 25]), (20541,[38, 4]), (5771,[38, 20]), (3438,[38, 5]),
   (12943,[38, 21]), (100000,[39]), (3390,[39, 11]), (7718,[39, 12]),
   (11247,[39, 18]), (1984,[39, 33]), (3234,[39, 19]), (4517,[39, 14]),
   (638,[39, 26]), (13787,[39, 20]), (4632,[39, 5]), (16735,[39, 21]),
   (2762,[39, 22]), (5916,[40, 18]), (1874,[40, 19]), (4435,[41, 18]),
   (5501,[41, 19]), (161,[41, 16]), (1104,[42, 33]), (161,[42, 25]),
   (1777,[42, 20]), (3031,[43]), (399,[43, 11]), (3720,[43, 12]),
   (1045,[43, 18]), (801,[43, 14]), (8313,[43, 20]), (1293,[43, 5]),
   (6791,[43, 9]), (1594,[43, 21]), (131,[43, 22]), (26234,[44]),
   (175,[44, 11]), (2674,[44, 12]), (7,[44, 25]), (5414,[44, 4]),
   (879,[44, 20]), (1519,[44, 5]), (1193,[44, 15]), (7160,[44, 21]),
   (1335,[44, 22]), (113,[24, 24, 28]), (17,[11, 24, 7]), (112,[11, 1, 14]),
   (34,[24, 1, 28]), (34,[11, 1, 7]), (118,[11, 18, 7]), (5,[11, 33, 7]),
   (135,[11, 3, 14]), (29,[11, 19, 9]), (35,[11, 19, 7]), (26,[11, 25, 7]),
   (316,[11, 26, 5]), (6,[11, 27, 7]), (107,[24, 28, 7]), (84,[24, 15, 7]),
   (18,[1, 12, 14]), (225,[1, 18, 9]), (392,[1, 18, 16]), (44,[1, 33, 7]),
   (47,[12, 14, 14]), (108,[12, 14, 5]), (263,[12, 14, 9]), (40,[1, 14, 7]),
   (257,[1, 26, 9]), (3,[1, 20, 7]), (1,[18, 18, 13]), (42,[18, 18, 20]),
   (13,[18, 18, 9]), (40,[18, 13, 19]), (14,[18, 13, 9]), (42,[18, 33, 7]),
   (145,[18, 13, 16]), (128,[2, 14, 14]), (42,[18, 14, 26]), (7,[18, 14, 5]),
   (51,[18, 14, 9]), (13,[18, 25, 7]), (19,[18, 20, 9]), (130,[2, 20, 7]),
   (92,[18, 27, 7]), (43,[18, 27, 16]), (21,[18, 28, 9]), (15,[2, 15, 7]),
   (109,[18, 16, 16]), (39,[13, 13, 26]), (4,[13, 13, 5]), (13,[33, 13, 7]),
   (69,[13, 19, 25]), (74,[13, 19, 27]), (93,[13, 19, 16]), (40,[33, 25, 7]),
   (654,[33, 4, 7]), (32,[33, 27, 7]), (132,[33, 5, 7]), (7,[33, 9, 7]),
   (152,[33, 7, 16]), (19,[19, 19, 25]), (28,[19, 19, 9]), (138,[3, 14, 14]),
   (40,[19, 26, 9]), (19,[19, 27, 9]), (280,[19, 27, 7]), (21,[19, 5, 9]),
   (128,[19, 15, 7]), (16,[19, 9, 16]), (102,[19, 16, 16]), (126,[14, 14, 5]),
   (41,[25, 25, 7]), (72,[14, 26, 5]), (155,[14, 26, 7]), (6,[14, 4, 16]),
   (4,[25, 27, 7]), (72,[25, 5, 7]), (26,[14, 28, 7]), (129,[14, 28, 16]),
   (28,[14, 15, 7]), (21,[25, 7, 16]), (38,[5, 5, 5]), (4,[15, 7, 16]),
   (1876,[45, 11]), (7057,[46, 5]), (8249,[47, 3]), (3298,[45, 2]),
   (5897,[48, 14]), (3452,[49, 14]), (1251,[50, 19]), (3842,[50, 18]),
   (12163,[47, 5]), (1605,[51, 28]), (1269,[52, 9]), (5410,[49, 11]),
   (5734,[53, 11]), (908,[54, 9]), (923,[51, 19]), (2762,[47, 14]),
   (9284,[55, 5]), (1510,[56, 16]), (6665,[57, 14]), (40921,[58, 1]),
   (2821,[59, 25]), (2213,[60, 1]), (87,[61, 11]), (320,[62, 11]),
   (11854,[63, 11]), (5374,[64, 25]), (245,[65, 24]), (814,[61, 18]),
   (15414,[66, 18]), (5999,[67, 1]), (9694,[68, 5]), (8614,[64, 4]),
   (623,[56, 18]), (3039,[63, 19]), (781,[69, 28]), (4116,[70, 9]),
   (1464,[71, 9]), (1648,[72, 13])]⟩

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
   factor72_nonneg S hbox hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphhStage2.Weights
