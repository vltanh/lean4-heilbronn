module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage2
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for BC_EF/rmpppmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage2.Weights

open IntervalCertificate Cover SignTrace
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-119863/1000000),[]), ((1),[0])]

theorem factor0_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor0.eval phys := by
  unfold factor0
  have hb : (119863/1000000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor1 : Polynomial := [((-21139/200000),[]), ((1),[1])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : (21139/200000) ≤ physical a h b c e f X 1 := by
    have h := (hbox 1).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((907/1000),[]), ((-1),[3])]

theorem factor2_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  have hb : physical a h b c e f X 3 ≤ (907/1000) := by
    have h := (hbox 3).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor3 : Polynomial := [((1),[]), ((-1),[5])]

theorem factor3_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb : physical a h b c e f X 5 ≤ (1) := by
    have h := (hbox 5).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor4 : Polynomial := [((-119863/1000000),[]), ((1),[13])]

theorem factor4_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  have hb : (119863/1000000) ≤ physical a h b c e f X 13 := by
    have h := (hbox 13).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor5 : Polynomial := [((881577/1000000),[]), ((-1),[2])]

theorem factor5_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb : physical a h b c e f X 2 ≤ (881577/1000000) := by
    have h := (hbox 2).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor6 : Polynomial := [((-701/1600),[]), ((1),[3])]

theorem factor6_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  have hb : (701/1600) ≤ physical a h b c e f X 3 := by
    have h := (hbox 3).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor7 : Polynomial := [((1),[]), ((-1),[12])]

theorem factor7_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  have hb : physical a h b c e f X 12 ≤ (1) := by
    have h := (hbox 12).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[3]), ((1),[5])]

theorem factor8_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor9 : Polynomial := [((544433/1000000),[]), ((-1),[4])]

theorem factor9_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor9.eval phys := by
  unfold factor9
  have hb : physical a h b c e f X 4 ≤ (544433/1000000) := by
    have h := (hbox 4).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor10 : Polynomial := [((-82578513/387941000),[]), ((-305362487/387941000),[2]), ((907/1000),[12])]

theorem factor10_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor10.eval phys := by
  unfold factor10
  have hbl : (21139/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (881577/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((387941/500000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (119863/1000000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor11 : Polynomial := [((198034073/200000000),[]), ((-1),[1, 3]), ((1),[1, 5]), ((-1),[5])]

theorem factor11_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),false,(198034073/200000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((906729/1000000),[]), ((-1),[3, 4]), ((1),[3, 10]), ((1),[4, 11]), ((-1),[10]), ((-1),[11])]

theorem factor12_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93271/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((297917/1000000),[]), ((-1),[1]), ((1),[1, 3]), ((-1),[3, 4])]

theorem factor13_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(702083/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-93/1000),[]), ((1),[3, 10]), ((1),[5]), ((-1),[5, 10]), ((-1),[11])]

theorem factor14_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-11639/40000),[]), ((1),[1, 3]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[11])]

theorem factor15_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(11639/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[4, 5]), ((-1),[5])]

theorem factor16_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-32501/100000),[]), ((-1),[1, 5]), ((1),[1, 11]), ((1),[5, 10])]

theorem factor17_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(32501/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((907/1000),[]), ((-1),[2, 3]), ((1),[2, 5]), ((-1),[5])]

theorem factor18_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-36271/200000),[]), ((-1),[1, 5]), ((1),[2, 5])]

theorem factor19_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(36271/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((134561/250000),[]), ((1),[2, 5]), ((-1),[2, 11]), ((-1),[5, 10])]

theorem factor20_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(134561/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-457/4000),[]), ((-1),[0, 1]), ((1),[0, 8]), ((1),[1, 9])]

theorem factor21_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(457/4000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-93/1000),[]), ((-1),[2, 5]), ((1),[2, 9]), ((1),[5, 8])]

theorem factor22_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1201/4000),[]), ((1),[0]), ((-1),[0, 1]), ((1),[1, 3])]

theorem factor23_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(1201/4000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-93/1000),[]), ((1),[1, 3]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[9])]

theorem factor24_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-26757/200000),[]), ((-1),[0, 2]), ((1),[2, 5])]

theorem factor25_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(26757/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((-12659/100000),[]), ((1),[4, 5]), ((-1),[4, 9]), ((-1),[5, 8]), ((1),[8])]

theorem factor26_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(12659/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((877006888367/1000000000000),[]), ((-1),[0]), ((1),[0, 2]), ((-1),[2, 3])]

theorem factor27_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),false,(877006888367/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((-93/1000),[]), ((1),[0]), ((-1),[0, 8]), ((1),[3, 8]), ((-1),[9])]

theorem factor28_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-312589/1000000),[]), ((1),[2]), ((-1),[2, 5]), ((1),[4, 5])]

theorem factor29_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(312589/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((687851/1000000),[]), ((-1),[0]), ((1),[0, 4]), ((-1),[3, 4])]

theorem factor30_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(312149/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((-93/1000),[]), ((1),[2]), ((-1),[2, 9]), ((1),[4, 9]), ((-1),[8])]

theorem factor31_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-10821/31250),[]), ((-1),[0]), ((1),[5])]

theorem factor32_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(10821/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((347/500),[]), ((1),[1, 3]), ((-1),[2, 3])]

theorem factor33_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),false,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((-93/1000),[]), ((-1),[5, 8]), ((1),[5, 12]), ((1),[8, 13]), ((-1),[9, 12])]

theorem factor34_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((-173651/1000000),[]), ((-1),[1, 3]), ((1),[2, 3])]

theorem factor35_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(173651/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((273373/500000),[]), ((-1),[2]), ((1),[2, 5]), ((-1),[4, 5])]

theorem factor36_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(273373/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((-182823/250000),[]), ((1),[1, 3]), ((-1),[1, 5]), ((1),[5])]

theorem factor37_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),true,(182823/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((-177341/1000000),[]), ((-1),[1, 3]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[13])]

theorem factor38_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(177341/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((-2807/25000),[]), ((-1),[2, 9]), ((1),[2, 13]), ((-1),[8, 13]), ((1),[9, 12])]

theorem factor39_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(2807/25000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((-7457/25000),[]), ((-1),[2, 5]), ((1),[2, 13]), ((1),[5, 12])]

theorem factor40_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor40.eval phys := by
  unfold factor40
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(7457/25000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor41 : Polynomial := [((-93/1000),[]), ((1),[4, 5]), ((-1),[4, 11]), ((-1),[5, 10]), ((1),[10])]

theorem factor41_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor42 : Polynomial := [((439443/1000000),[]), ((-1),[5, 10]), ((1),[5, 12]), ((1),[10, 13]), ((-1),[11, 12])]

theorem factor42_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),false,(439443/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor43 : Polynomial := [((-93/1000),[]), ((-1),[4, 11]), ((1),[4, 13]), ((1),[10]), ((-1),[10, 13]), ((1),[11, 12]), ((-1),[12])]

theorem factor43_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor43.eval phys := by
  unfold factor43
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor44 : Polynomial := [((-173519/1000000),[]), ((1),[4, 5]), ((-1),[4, 13]), ((-1),[5, 12]), ((1),[12])]

theorem factor44_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor44.eval phys := by
  unfold factor44
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(173519/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor45 : Polynomial := [((-38579/250000),[]), ((1),[4, 9]), ((-1),[4, 13]), ((-1),[8]), ((1),[8, 13]), ((-1),[9, 12]), ((1),[12])]

theorem factor45_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor45.eval phys := by
  unfold factor45
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(38579/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor46 : Polynomial := [((-440081/1000000),[]), ((-1),[1]), ((1),[1, 13]), ((-1),[4, 13]), ((1),[12])]

theorem factor46_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor46.eval phys := by
  unfold factor46
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(440081/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor47 : Polynomial := [((787137/1000000),[]), ((-1),[3, 12]), ((-1),[5]), ((1),[5, 12]), ((1),[13])]

theorem factor47_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor47.eval phys := by
  unfold factor47
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor48 : Polynomial := [((-23409/125000),[]), ((-1),[1]), ((1),[1, 11]), ((-1),[4, 11]), ((1),[10])]

theorem factor48_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor48.eval phys := by
  unfold factor48
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(23409/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor49 : Polynomial := [((-4199/40000),[]), ((1),[3, 8]), ((-1),[3, 10]), ((-1),[8, 11]), ((-1),[9]), ((1),[9, 10]), ((1),[11])]

theorem factor49_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor49.eval phys := by
  unfold factor49
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(4199/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor50 : Polynomial := [((178861/200000),[]), ((1),[1]), ((-1),[1, 13]), ((1),[4, 13]), ((-1),[12])]

theorem factor50_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor50.eval phys := by
  unfold factor50
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),false,(178861/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor51 : Polynomial := [((21057/31250),[]), ((-1),[3, 4]), ((1),[3, 12]), ((1),[4, 13]), ((-1),[12]), ((-1),[13])]

theorem factor51_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor51.eval phys := by
  unfold factor51
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(10193/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor52 : Polynomial := [((151549/250000),[]), ((1),[1, 5]), ((-1),[1, 11]), ((-1),[5, 10])]

theorem factor52_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor52.eval phys := by
  unfold factor52
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),false,(151549/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor53 : Polynomial := [((-93/1000),[]), ((1),[1, 9]), ((-1),[1, 11]), ((1),[8, 11]), ((-1),[9, 10])]

theorem factor53_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor53.eval phys := by
  unfold factor53
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor54 : Polynomial := [((-13713/40000),[]), ((-1),[1, 11]), ((1),[1, 13]), ((-1),[10, 13]), ((1),[11, 12])]

theorem factor54_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor54.eval phys := by
  unfold factor54
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,8,9),true,(13713/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor55 : Polynomial := [((-721717/1000000),[]), ((1),[2, 3]), ((-1),[2, 5]), ((1),[5])]

theorem factor55_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor55.eval phys := by
  unfold factor55
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(721717/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor56 : Polynomial := [((-11319/62500),[]), ((-1),[2]), ((1),[2, 13]), ((-1),[4, 13]), ((1),[12])]

theorem factor56_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor56.eval phys := by
  unfold factor56
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(11319/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor57 : Polynomial := [((-65801/500000),[]), ((-1),[2]), ((1),[2, 11]), ((-1),[4, 11]), ((1),[10])]

theorem factor57_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor57.eval phys := by
  unfold factor57
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(65801/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor58 : Polynomial := [((-38331/250000),[]), ((-1),[2, 11]), ((1),[2, 13]), ((-1),[10, 13]), ((1),[11, 12])]

theorem factor58_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor58.eval phys := by
  unfold factor58
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(38331/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor59 : Polynomial := [((-1),[2, 3]), ((1),[2, 5]), ((1),[3, 4]), ((-1),[4, 5])]

theorem factor59_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor59.eval phys := by
  unfold factor59
  have hc := S.central_quad_ceilings.2
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor60 : Polynomial := [((-21139/200000),[]), ((1),[1]), ((-1),[1, 3]), ((1),[3, 4])]

theorem factor60_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor60.eval phys := by
  unfold factor60
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),false,(178861/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor61 : Polynomial := [((-721717/1000000),[]), ((1),[3, 4]), ((-1),[4, 5]), ((1),[5])]

theorem factor61_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor61.eval phys := by
  unfold factor61
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),false,(278283/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor62 : Polynomial := [((-357907/1000000),[]), ((-1),[2, 5]), ((1),[2, 11]), ((1),[5, 10])]

theorem factor62_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor62.eval phys := by
  unfold factor62
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(357907/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor63 : Polynomial := [((412879/1000000),[]), ((1),[0, 1]), ((-1),[0, 8]), ((-1),[1, 9])]

theorem factor63_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor63.eval phys := by
  unfold factor63
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),false,(412879/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor64 : Polynomial := [((775908536049/1000000000000),[]), ((1),[0, 2]), ((-1),[2, 5])]

theorem factor64_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor64.eval phys := by
  unfold factor64
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor65 : Polynomial := [((-192919/500000),[]), ((1),[0]), ((-1),[0, 2]), ((1),[2, 3])]

theorem factor65_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor65.eval phys := by
  unfold factor65
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(192919/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor66 : Polynomial := [((210182299761/500000000000),[]), ((1),[2, 9]), ((-1),[2, 13]), ((1),[8, 13]), ((-1),[9, 12])]

theorem factor66_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor66.eval phys := by
  unfold factor66
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),false,(210182299761/500000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor67 : Polynomial := [((9522519033/12500000000),[]), ((1),[2, 5]), ((-1),[2, 13]), ((-1),[5, 12])]

theorem factor67_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor67.eval phys := by
  unfold factor67
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),false,(9522519033/12500000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor68 : Polynomial := [((-1),[4, 11]), ((1),[4, 13]), ((1),[10]), ((-1),[10, 13]), ((1),[11, 12]), ((-1),[12])]

theorem factor68_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor68.eval phys := by
  unfold factor68
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor69 : Polynomial := [((1),[4, 5]), ((-1),[4, 13]), ((-1),[5, 12]), ((1),[12])]

theorem factor69_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor69.eval phys := by
  unfold factor69
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(173519/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor70 : Polynomial := [((553961/1000000),[]), ((-1),[4, 5]), ((1),[4, 13]), ((1),[5, 12]), ((-1),[12])]

theorem factor70_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor70.eval phys := by
  unfold factor70
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(553961/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor71 : Polynomial := [((233337/500000),[]), ((-1),[4, 9]), ((1),[4, 13]), ((1),[8]), ((-1),[8, 13]), ((1),[9, 12]), ((-1),[12])]

theorem factor71_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor71.eval phys := by
  unfold factor71
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),false,(233337/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor72 : Polynomial := [((1),[3, 10]), ((1),[5]), ((-1),[5, 10]), ((-1),[11])]

theorem factor72_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor72.eval phys := by
  unfold factor72
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor73 : Polynomial := [((510061/1000000),[]), ((1),[1]), ((-1),[1, 11]), ((1),[4, 11]), ((-1),[10])]

theorem factor73_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor73.eval phys := by
  unfold factor73
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),false,(510061/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor74 : Polynomial := [((66293/250000),[]), ((-1),[3, 8]), ((1),[3, 10]), ((1),[8, 11]), ((1),[9]), ((-1),[9, 10]), ((-1),[11])]

theorem factor74_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor74.eval phys := by
  unfold factor74
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),false,(66293/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor75 : Polynomial := [((36549/125000),[]), ((1),[2]), ((-1),[2, 11]), ((1),[4, 11]), ((-1),[10])]

theorem factor75_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor75.eval phys := by
  unfold factor75
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),false,(36549/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor76 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[1, 5])]

theorem factor76_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor76.eval phys := by
  unfold factor76
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor77 : Polynomial := [((-93/1000),[]), ((-1),[2, 3]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[13])]

theorem factor77_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor77.eval phys := by
  unfold factor77
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62, factor63, factor64, factor65, factor66, factor67, factor68, factor69, factor70, factor71, factor72, factor73, factor74, factor75, factor76, factor77]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60, .physical 61, .physical 62, .physical 63, .physical 64, .physical 65, .physical 66, .physical 67, .physical 68, .physical 69, .physical 70, .physical 71, .physical 72, .physical 73, .physical 74, .physical 75, .physical 76, .physical 77],
  [(11200000000000,[0, 1]), (87600000000000,[1, 2]), (10200000000000,[1, 3]), (5600000000000,[1, 4]),
   (86200000000000,[5, 3]), (7800000000000,[5, 4]), (3400000000000,[6, 7]), (4200000000000,[3, 7]),
   (24400000000000,[8, 9]), (3200000000000,[10, 2]), (25600000000000,[11, 12]), (25600000000000,[13, 14]),
   (25600000000000,[15, 16]), (60000000000000,[17, 18]), (60000000000000,[19, 14]), (60000000000000,[11, 20]),
   (1200000000000,[18, 21]), (1200000000000,[22, 23]), (1200000000000,[24, 25]), (1000000000000,[26, 27]),
   (1200000000000,[19, 28]), (1000000000000,[29, 28]), (1000000000000,[22, 30]), (1000000000000,[31, 32]),
   (108800000000000,[26, 33]), (15600000000000,[34, 35]), (108800000000000,[36, 24]), (108800000000000,[22, 13]),
   (108800000000000,[31, 37]), (15600000000000,[22, 38]), (15600000000000,[39, 11]), (15600000000000,[40, 24]),
   (142800000000000,[41, 38]), (142800000000000,[42, 13]), (200000000000000,[43, 37]), (167600000000000,[44, 15]),
   (165600000000000,[45, 15]), (57200000000000,[14, 46]), (32400000000000,[47, 48]), (165600000000000,[49, 50]),
   (25000000000000,[51, 52]), (165600000000000,[51, 53]), (32400000000000,[16, 54]), (67600000000000,[43, 55]),
   (67600000000000,[14, 56]), (67600000000000,[47, 57]), (67600000000000,[16, 58]), (22000000000000,[59]),
   (126265600000,[11]), (51638656000,[12]), (53260400000,[60]), (131869888400000,[14]),
   (17314000000,[15]), (78807600000,[61]), (25600000000,[17]), (249100000000,[55]),
   (91600000000,[19]), (10221900000,[62]), (88400000000,[63]), (219825599000000,[22]),
   (111600000000,[23]), (94327745200000,[24]), (88400000000,[64]), (15793111633,[26]),
   (73410000000,[65]), (1530215000000,[28]), (25400000000,[36]), (93000000000,[30]),
   (204510841600000,[31]), (93000000000,[32]), (122192000000,[33]), (66308955600000,[34]),
   (131200000000,[38]), (46657694000,[66]), (149200000000,[67]), (63124294800000,[41]),
   (57452400000,[42]), (200000000000,[37, 68]), (146258400000,[43]), (104046469200000,[43]),
   (200000000000,[15, 69]), (58195000000,[44]), (32590000000,[70]), (14540000000,[71]),
   (200000000000,[46, 72]), (88016200000,[14]), (64260000000,[50]), (163908000000,[47]),
   (103238800000,[73]), (96908000000,[74]), (45900000000,[51]), (202014745600000,[53]),
   (13200000000,[54]), (86800000000,[56]), (10461200000,[75]), (86800000000,[58]),
   (10000000000000,[76]), (165600000000000,[24, 68]), (15400800000000,[43]), (6400000000000,[77])]⟩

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
   factor77_nonneg S hbox hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage2.Weights
