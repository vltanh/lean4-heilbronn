module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpppStage2
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for AB_EF/rmppmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpppStage2.Weights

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

def factor1 : Polynomial := [((-83193/116807),[]), ((200000/116807),[5])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : (83193/200000) ≤ physical a h b c e f X 5 := by
    have h := (hbox 5).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((119149000/100330509),[]), ((-157000000/100330509),[13])]

theorem factor2_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  have hb : physical a h b c e f X 13 ≤ (119149/157000) := by
    have h := (hbox 13).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor3 : Polynomial := [((-93/250),[]), ((-1),[1, 3]), ((1),[3])]

theorem factor3_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((100/29),[]), ((-100/29),[12])]

theorem factor4_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  have hb : physical a h b c e f X 12 ≤ (1) := by
    have h := (hbox 12).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor5 : Polynomial := [((-93/250),[]), ((-1),[1, 3]), ((1),[3, 12])]

theorem factor5_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := S.ear_bounds.right_box_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((842335/722472),[]), ((-125000/90309),[0])]

theorem factor6_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  have hb : physical a h b c e f X 0 ≤ (168467/200000) := by
    have h := (hbox 0).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor7 : Polynomial := [((-105695/484162),[]), ((500000/242081),[1])]

theorem factor7_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  have hb : (21139/200000) ≤ physical a h b c e f X 1 := by
    have h := (hbox 1).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor8 : Polynomial := [((181400/98207),[]), ((-200000/98207),[3])]

theorem factor8_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  have hb : physical a h b c e f X 3 ≤ (907/1000) := by
    have h := (hbox 3).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor9 : Polynomial := [((881577/775882),[]), ((-500000/387941),[4])]

theorem factor9_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor9.eval phys := by
  unfold factor9
  have hb : physical a h b c e f X 4 ≤ (881577/1000000) := by
    have h := (hbox 4).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor10 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[0, 2])]

theorem factor10_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[1, 5])]

theorem factor11_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-124000/169859),[]), ((1000000/509577),[2])]

theorem factor12_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor12.eval phys := by
  unfold factor12
  have hb : (93/250) ≤ physical a h b c e f X 2 := by
    have h := (hbox 2).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor13 : Polynomial := [((-83193/98207),[]), ((200000/98207),[3])]

theorem factor13_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor13.eval phys := by
  unfold factor13
  have hb : (83193/200000) ≤ physical a h b c e f X 3 := by
    have h := (hbox 3).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor14 : Polynomial := [((712882/607223),[]), ((-1000000/607223),[8])]

theorem factor14_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor14.eval phys := by
  unfold factor14
  have hb : physical a h b c e f X 8 ≤ (356441/500000) := by
    have h := (hbox 8).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor15 : Polynomial := [((-119863/620658),[]), ((500000/310329),[9])]

theorem factor15_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor15.eval phys := by
  unfold factor15
  have hb : (119863/1000000) ≤ physical a h b c e f X 9 := by
    have h := (hbox 9).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor16 : Polynomial := [((-18818491/100330509),[]), ((157000000/100330509),[13])]

theorem factor16_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor16.eval phys := by
  unfold factor16
  have hb : (119863/1000000) ≤ physical a h b c e f X 13 := by
    have h := (hbox 13).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor17 : Polynomial := [((519154970409/1000000000000),[]), ((1),[0, 1]), ((-1),[1, 5])]

theorem factor17_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-128963/1000000),[]), ((-1),[0, 1]), ((1),[0, 8]), ((1),[1, 9])]

theorem factor18_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(128963/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((740521/620658),[]), ((-500000/310329),[9])]

theorem factor19_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor19.eval phys := by
  unfold factor19
  have hb : physical a h b c e f X 9 ≤ (740521/1000000) := by
    have h := (hbox 9).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor20 : Polynomial := [((775908536049/1000000000000),[]), ((1),[0, 2]), ((-1),[2, 5])]

theorem factor20_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-93/1000),[]), ((-1),[0, 2]), ((1),[0, 8]), ((1),[2, 9])]

theorem factor21_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-93/1000),[]), ((1),[0]), ((-1),[0, 8]), ((1),[3, 8]), ((-1),[9])]

theorem factor22_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((181400/79607),[]), ((-200000/79607),[11])]

theorem factor23_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor23.eval phys := by
  unfold factor23
  have hb : physical a h b c e f X 11 ≤ (907/1000) := by
    have h := (hbox 11).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor24 : Polynomial := [((-93/1000),[]), ((-1),[0, 4]), ((1),[4, 5])]

theorem factor24_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((589857/484162),[]), ((-500000/242081),[1])]

theorem factor25_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor25.eval phys := by
  unfold factor25
  have hb : physical a h b c e f X 1 ≤ (589857/1000000) := by
    have h := (hbox 1).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor26 : Polynomial := [((728301/1000000),[]), ((1),[0, 4]), ((-1),[4, 5])]

theorem factor26_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),false,(728301/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((-93/1000),[]), ((-1),[0, 8]), ((1),[5, 8])]

theorem factor27_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((293859/169859),[]), ((-1000000/509577),[2])]

theorem factor28_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor28.eval phys := by
  unfold factor28
  have hb : physical a h b c e f X 2 ≤ (881577/1000000) := by
    have h := (hbox 2).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor29 : Polynomial := [((-223461/683539),[]), ((1000000/683539),[10])]

theorem factor29_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor29.eval phys := by
  unfold factor29
  have hb : (223461/1000000) ≤ physical a h b c e f X 10 := by
    have h := (hbox 10).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor30 : Polynomial := [((-101793/79607),[]), ((200000/79607),[11])]

theorem factor30_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor30.eval phys := by
  unfold factor30
  have hb : (101793/200000) ≤ physical a h b c e f X 11 := by
    have h := (hbox 11).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor31 : Polynomial := [((-48757/500000),[]), ((-1),[0, 8]), ((1),[0, 10]), ((1),[8, 11]), ((-1),[9, 10])]

theorem factor31_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(48757/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-93/1000),[]), ((-1),[0, 8]), ((1),[0, 12]), ((1),[8, 13]), ((-1),[9, 12])]

theorem factor32_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-105695/775882),[]), ((500000/387941),[4])]

theorem factor33_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor33.eval phys := by
  unfold factor33
  have hb : (21139/200000) ≤ physical a h b c e f X 4 := by
    have h := (hbox 4).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor34 : Polynomial := [((907000/683539),[]), ((-1000000/683539),[10])]

theorem factor34_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor34.eval phys := by
  unfold factor34
  have hb : physical a h b c e f X 10 ≤ (907/1000) := by
    have h := (hbox 10).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor35 : Polynomial := [((-93/1000),[]), ((-1),[1, 9]), ((1),[2, 9])]

theorem factor35_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((-93/1000),[]), ((-1),[1, 13]), ((1),[2, 13])]

theorem factor36_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((-105659/607223),[]), ((1000000/607223),[8])]

theorem factor37_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor37.eval phys := by
  unfold factor37
  have hb : (105659/1000000) ≤ physical a h b c e f X 8 := by
    have h := (hbox 8).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor38 : Polynomial := [((-135401/1000000),[]), ((1),[1, 3]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[9])]

theorem factor38_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(135401/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((-93/1000),[]), ((1),[1]), ((-1),[1, 9]), ((1),[4, 9]), ((-1),[8])]

theorem factor39_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((-71/29),[]), ((100/29),[12])]

theorem factor40_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor40.eval phys := by
  unfold factor40
  have hb : (71/100) ≤ physical a h b c e f X 12 := by
    have h := (hbox 12).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor41 : Polynomial := [((-9909/100000),[]), ((-1),[1, 9]), ((1),[1, 11]), ((-1),[8, 11]), ((1),[9, 10])]

theorem factor41_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(9909/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor42 : Polynomial := [((-83193/200000),[]), ((1),[2, 3]), ((-1),[2, 5]), ((1),[5])]

theorem factor42_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(83193/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor43 : Polynomial := [((721/1000),[]), ((-1),[2, 3]), ((1),[2, 5]), ((-1),[5])]

theorem factor43_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor43.eval phys := by
  unfold factor43
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor44 : Polynomial := [((-93/1000),[]), ((-1),[2, 3]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[13])]

theorem factor44_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor44.eval phys := by
  unfold factor44
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor45 : Polynomial := [((200000/116807),[]), ((-200000/116807),[5])]

theorem factor45_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor45.eval phys := by
  unfold factor45
  have hb : physical a h b c e f X 5 ≤ (1) := by
    have h := (hbox 5).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor46 : Polynomial := [((-93/1000),[]), ((-1),[2]), ((1),[2, 11]), ((-1),[4, 11]), ((1),[10])]

theorem factor46_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor46.eval phys := by
  unfold factor46
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor47 : Polynomial := [((-93/1000),[]), ((-1),[2, 5]), ((1),[2, 9]), ((1),[5, 8])]

theorem factor47_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor47.eval phys := by
  unfold factor47
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor48 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[3, 10]), ((1),[4, 11]), ((-1),[10]), ((-1),[11])]

theorem factor48_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor48.eval phys := by
  unfold factor48
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor49 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[3, 12]), ((1),[4, 13]), ((-1),[12]), ((-1),[13])]

theorem factor49_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor49.eval phys := by
  unfold factor49
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor50 : Polynomial := [((-93/1000),[]), ((-1),[3, 10]), ((-1),[5]), ((1),[5, 10]), ((1),[11])]

theorem factor50_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor50.eval phys := by
  unfold factor50
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor51 : Polynomial := [((-47439/500000),[]), ((-1),[3, 8]), ((1),[3, 12]), ((1),[8, 13]), ((1),[9]), ((-1),[9, 12]), ((-1),[13])]

theorem factor51_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor51.eval phys := by
  unfold factor51
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(47439/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor52 : Polynomial := [((-93/1000),[]), ((-1),[3, 10]), ((1),[3, 12]), ((1),[10, 13]), ((1),[11]), ((-1),[11, 12]), ((-1),[13])]

theorem factor52_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor52.eval phys := by
  unfold factor52
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor53 : Polynomial := [((-31193/200000),[]), ((1),[4, 5]), ((-1),[4, 9]), ((-1),[5, 8]), ((1),[8])]

theorem factor53_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor53.eval phys := by
  unfold factor53
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(31193/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor54 : Polynomial := [((79607/200000),[]), ((-1),[4, 5]), ((1),[4, 11]), ((1),[5, 10]), ((-1),[10])]

theorem factor54_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor54.eval phys := by
  unfold factor54
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),false,(79607/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor55 : Polynomial := [((-93/1000),[]), ((1),[4, 9]), ((-1),[4, 11]), ((-1),[8]), ((1),[8, 11]), ((-1),[9, 10]), ((1),[10])]

theorem factor55_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor55.eval phys := by
  unfold factor55
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor56 : Polynomial := [((-93/1000),[]), ((1),[4, 11]), ((-1),[4, 13]), ((-1),[10]), ((1),[10, 13]), ((-1),[11, 12]), ((1),[12])]

theorem factor56_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor56.eval phys := by
  unfold factor56
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor57 : Polynomial := [((-29343/250000),[]), ((1),[5, 10]), ((-1),[5, 12]), ((-1),[10, 13]), ((1),[11, 12])]

theorem factor57_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor57.eval phys := by
  unfold factor57
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(29343/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor58 : Polynomial := [((-64291/500000),[]), ((-1),[8, 11]), ((1),[8, 13]), ((1),[9, 10]), ((-1),[9, 12]), ((-1),[10, 13]), ((1),[11, 12])]

theorem factor58_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor58.eval phys := by
  unfold factor58
  have hb := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(64291/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor59 : Polynomial := [((551/1000),[]), ((-1),[3, 4]), ((1),[3, 12]), ((1),[4, 5]), ((-1),[5, 12]), ((-1),[13])]

theorem factor59_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor59.eval phys := by
  unfold factor59
  have hc := S.domain.quad_checked hs (q := (3,4,5,9)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor60 : Polynomial := [((551/1000),[]), ((-1),[3, 4]), ((1),[3, 12]), ((1),[4, 9]), ((-1),[8]), ((1),[8, 13]), ((-1),[9, 12]), ((-1),[13])]

theorem factor60_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor60.eval phys := by
  unfold factor60
  have hc := S.domain.quad_checked hs (q := (3,4,7,9)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor61 : Polynomial := [((1),[0, 1]), ((-1),[0, 2]), ((-1),[1, 3]), ((1),[2, 3])]

theorem factor61_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor61.eval phys := by
  unfold factor61
  have hc := S.contact_orders.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor62 : Polynomial := [((1),[1, 3]), ((-1),[1, 5]), ((-1),[2, 3]), ((1),[2, 5])]

theorem factor62_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor62.eval phys := by
  unfold factor62
  have hc := S.contact_orders.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor63 : Polynomial := [((1),[0, 1]), ((-1),[0, 4]), ((-1),[1, 5]), ((1),[4, 5])]

theorem factor63_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor63.eval phys := by
  unfold factor63
  have hc := S.contact_orders.2.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor64 : Polynomial := [((-1),[0, 2]), ((1),[0, 4]), ((1),[2, 5]), ((-1),[4, 5])]

theorem factor64_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor64.eval phys := by
  unfold factor64
  have hc := S.contact_orders.2.2.2
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor65 : Polynomial := [((-1),[2, 3]), ((1),[2, 5]), ((1),[3, 4]), ((-1),[4, 5])]

theorem factor65_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor65.eval phys := by
  unfold factor65
  have hc := S.central_quad_ceilings.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor66 : Polynomial := [((-119863/722472),[]), ((125000/90309),[0])]

theorem factor66_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor66.eval phys := by
  unfold factor66
  have hb : (119863/1000000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor67 : Polynomial := [((-8307477473211247/31250000000000000),[]), ((19661/62500),[4, 5]), ((-88964143573/500000000000),[4, 9]), ((-68323856427/500000000000),[4, 13]), ((-1023/1000),[5, 8]), ((88553/125000),[5, 12]), ((88964143573/500000000000),[8]), ((422535856427/500000000000),[8, 13]), ((-422535856427/500000000000),[9, 12]), ((68323856427/500000000000),[12])]

theorem factor67_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor67.eval phys := by
  unfold factor67
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(19661/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hrel : 0 ≤ ([((-1),[4, 8, 13, 13]), ((-1),[5, 8, 12, 13]), ((1),[4, 5, 8, 13]), ((1),[8, 12, 13]), ((1),[4, 8, 13]), ((1),[5, 8, 12]), ((-1),[4, 5, 8]), ((-1),[8, 12]), ((1),[4, 4, 13, 13]), ((1),[4, 5, 12, 13]), ((-1),[4, 4, 5, 13]), ((-2),[4, 12, 13]), ((1),[4, 9, 12, 13]), ((1),[5, 9, 12, 12]), ((-2),[4, 5, 9, 12]), ((-1),[9, 12, 12]), ((-1),[4, 4, 9, 13]), ((1),[4, 4, 5, 9]), ((1),[4, 9, 12]), ((-1),[5, 12, 12]), ((1),[4, 5, 12]), ((1),[12, 12]), ((1023/1000),[8]), ((1023/1000),[4, 13]), ((-1023/1000),[4, 9]), ((-1023/1000),[12]), ((-1023/1000),[5, 8]), ((1023/1000),[5, 12])] : IntervalCertificate.Polynomial).eval phys := by
    have hs' := S.domain.pentagon_support hs (a := 9) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
    norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
      OneCorner.LowerCentralSidePair.supportRate] at hs' ⊢
    nlinarith only [hs']
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0]

def factor68 : Polynomial := [((-92998985439/500000000000),[]), ((-64593/200000),[1]), ((298839/500000),[1, 3]), ((141531/500000),[1, 5]), ((-274713/1000000),[1, 9]), ((135401/1000000),[2]), ((-93/1000),[2, 3]), ((-18893/1000000),[2, 5]), ((-30657/100000),[2, 9]), ((93/500),[3, 4]), ((-391839/500000),[3, 8]), ((135401/1000000),[4, 5]), ((-101793/200000),[4, 9]), ((-93/1000),[5]), ((-30657/100000),[5, 8]), ((101793/200000),[8]), ((391839/500000),[9])]

theorem factor68_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor68.eval phys := by
  unfold factor68
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(30657/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(141531/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(83193/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(135401/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(345339/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor69 : Polynomial := [((-104977058211/500000000000),[]), ((72507/1000000),[2, 5]), ((-673869/1000000),[2, 11]), ((300681/500000),[2, 13]), ((349131/1000000),[5, 10]), ((-210819/500000),[5, 12]), ((-1023/1000),[10, 13]), ((1023/1000),[11, 12])]

theorem factor69_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor69.eval phys := by
  unfold factor69
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(300681/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(349131/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hrel : 0 ≤ ([((1),[2, 2, 11, 13]), ((1),[2, 5, 11, 12]), ((-1),[2, 2, 5, 11]), ((1),[2, 5, 10, 13]), ((1),[5, 5, 10, 12]), ((-1),[2, 5, 5, 10]), ((-1),[2, 2, 5, 13]), ((-1),[2, 5, 5, 12]), ((1),[2, 2, 5, 5]), ((-1023/1000),[2, 11]), ((1023/1000),[2, 5]), ((-1023/1000),[10, 13]), ((1023/1000),[11, 12]), ((-1023/1000),[5, 12])] : IntervalCertificate.Polynomial).eval phys := by
    have hs' := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
    norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
      OneCorner.LowerCentralSidePair.supportRate] at hs' ⊢
    nlinarith only [hs']
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0]

def factor70 : Polynomial := [((-19904774283/5000000000000),[]), ((-93/1000),[0, 1]), ((93/1000),[0, 4]), ((699777/1000000),[0, 8]), ((-49777/200000),[0, 12]), ((93/1000),[1, 5]), ((93/1000),[1, 9]), ((-93/1000),[1, 13]), ((-93/1000),[4, 5]), ((-93/1000),[4, 9]), ((93/1000),[4, 13]), ((-5967374831/5000000000),[5, 8]), ((3712914831/5000000000),[5, 12]), ((93/1000),[8]), ((2468489831/5000000000),[8, 13]), ((-2468489831/5000000000),[9, 12]), ((-93/1000),[12])]

theorem factor70_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor70.eval phys := by
  unfold factor70
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(89473/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(68377/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor71 : Polynomial := [((-94423902407/250000000000),[]), ((93/1000),[2]), ((52593/250000),[2, 3]), ((93/500),[2, 5]), ((-99093/250000),[2, 11]), ((-93/1000),[2, 13]), ((170953/500000),[3, 4]), ((29681/500000),[3, 10]), ((-170953/500000),[3, 12]), ((461499/1000000),[4, 5]), ((-83193/200000),[4, 11]), ((-7361/25000),[4, 13]), ((134867/500000),[5]), ((-227867/500000),[5, 10]), ((-461499/1000000),[5, 12]), ((83193/200000),[10]), ((-83193/200000),[10, 13]), ((-29681/500000),[11]), ((83193/200000),[11, 12]), ((7361/25000),[12]), ((170953/500000),[13])]

theorem factor71_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor71.eval phys := by
  unfold factor71
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(83193/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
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
    (⟨areaIndex (2,4,9),true,(181367/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(170953/500000)⟩ : Endpoint) (by decide +kernel)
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
    (⟨areaIndex (2,3,8),false,(461499/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(75843/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor72 : Polynomial := [((-94220577/500000000),[]), ((-259501/1000000),[0]), ((141531/500000),[0, 2]), ((157/250),[0, 4]), ((-368499/1000000),[0, 8]), ((-93/1000),[2]), ((121353/1000000),[2, 3]), ((-6483/200000),[2, 5]), ((-279/1000),[2, 9]), ((93/500),[3, 4]), ((-445501/1000000),[3, 8]), ((-93/1000),[4, 5]), ((-407/500),[4, 9]), ((121353/1000000),[5]), ((-279/1000),[5, 8]), ((407/500),[8]), ((445501/1000000),[9])]

theorem factor72_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor72.eval phys := by
  unfold factor72
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(141531/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(121353/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(352501/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor73 : Polynomial := [((-92999487/500000000),[]), ((-352501/1000000),[0]), ((279/1000),[0, 2]), ((721/1000),[0, 4]), ((-338177/1000000),[0, 8]), ((28353/1000000),[2, 3]), ((-28353/1000000),[2, 5]), ((-279/1000),[2, 9]), ((93/500),[3, 4]), ((-352501/1000000),[3, 8]), ((-93/500),[4, 5]), ((-721/1000),[4, 9]), ((214353/1000000),[5]), ((-154661/500000),[5, 8]), ((721/1000),[8]), ((352501/1000000),[9])]

theorem factor73_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor73.eval phys := by
  unfold factor73
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(154661/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(352501/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hl2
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
    (⟨areaIndex (0,4,7),true,(121353/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor74 : Polynomial := [((-90407363883/500000000000),[]), ((-391839/500000),[0]), ((93/1000),[0, 2]), ((-93/1000),[0, 4]), ((1),[0, 10]), ((-4919/6250),[2]), ((-93097/1000000),[2, 3]), ((-93/1000),[2, 5]), ((880137/1000000),[2, 11]), ((93097/1000000),[3, 4]), ((-372709/1000000),[3, 10]), ((93/1000),[4, 5]), ((-880137/1000000),[4, 11]), ((410969/1000000),[5]), ((-627291/1000000),[5, 10]), ((880137/1000000),[10]), ((372709/1000000),[11])]

theorem factor74_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor74.eval phys := by
  unfold factor74
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),false,(880137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(317969/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(93097/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(154661/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(345339/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor75 : Polynomial := [((31093080441/200000000000),[]), ((195473/1000000),[2]), ((-93/1000),[2, 3]), ((93/1000),[2, 5]), ((-171627/250000),[2, 11]), ((98207/200000),[2, 13]), ((-176737/1000000),[3, 4]), ((181367/500000),[3, 10]), ((-93/1000),[3, 12]), ((176737/1000000),[4, 5]), ((-78373/250000),[4, 11]), ((101793/200000),[4, 13]), ((-3/1000000),[5]), ((-181367/500000),[5, 10]), ((93/1000),[5, 12]), ((78373/250000),[10]), ((-1),[10, 13]), ((-181367/500000),[11]), ((1),[11, 12]), ((-101793/200000),[12]), ((93/1000),[13])]

theorem factor75_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor75.eval phys := by
  unfold factor75
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(181367/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(83193/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),false,(116807/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(176737/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(102473/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor76 : Polynomial := [((-11624892441/125000000000),[]), ((-345339/500000),[0]), ((279/1000),[0, 2]), ((83193/200000),[0, 4]), ((11697/125000),[2]), ((-93/1000),[2, 3]), ((-34947/125000),[2, 5]), ((93/1000),[3, 4]), ((-415389/1000000),[4, 5]), ((345339/500000),[5])]

theorem factor76_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor76.eval phys := by
  unfold factor76
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(11697/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(345339/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(83193/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor77 : Polynomial := [((-209460089883/500000000000),[]), ((-345339/500000),[0]), ((279/1000),[0, 2]), ((721/1000),[0, 4]), ((186097/1000000),[2]), ((-97/1000000),[2, 3]), ((-93/500),[2, 5]), ((-279/1000),[2, 11]), ((402853/1000000),[3, 4]), ((-345339/500000),[3, 10]), ((-54189/250000),[4, 5]), ((-721/1000),[4, 11]), ((100689/250000),[5]), ((-154661/500000),[5, 10]), ((721/1000),[10]), ((345339/500000),[11])]

theorem factor77_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor77.eval phys := by
  unfold factor77
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(154661/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(93097/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),true,(77439/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(345339/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62, factor63, factor64, factor65, factor66, factor67, factor68, factor69, factor70, factor71, factor72, factor73, factor74, factor75, factor76, factor77]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60, .physical 61, .physical 62, .physical 63, .physical 64, .physical 65, .physical 66, .physical 67, .physical 68, .physical 69, .physical 70, .physical 71, .physical 72, .physical 73, .physical 74, .physical 75, .physical 76, .physical 77],
  [(18,[0, 1]), (48,[0, 2]), (40,[3, 4]), (27,[5, 6]),
   (1,[5, 7]), (6,[5, 8]), (59,[5, 9]), (13,[5, 1]),
   (21,[10, 7]), (14,[11, 12]), (11,[11, 13]), (434,[11, 14]),
   (323,[11, 15]), (22,[11, 16]), (130,[17, 4]), (8,[18, 13]),
   (323,[18, 19]), (5,[20, 4]), (7,[21, 13]), (53,[22, 12]),
   (35,[22, 23]), (7,[22, 4]), (11,[24, 25]), (43,[26, 4]),
   (193,[27, 25]), (27,[27, 28]), (11,[27, 8]), (203,[27, 9]),
   (323,[27, 19]), (25,[27, 29]), (8,[27, 30]), (12,[27, 2]),
   (36,[31, 23]), (186,[32]), (276,[32, 7]), (9,[32, 12]),
   (25,[32, 13]), (203,[32, 33]), (25,[32, 34]), (63,[32, 30]),
   (97,[35]), (32,[35, 25]), (92,[35, 13]), (150,[35, 1]),
   (323,[35, 19]), (84,[35, 23]), (3,[35, 4]), (63,[35, 16]),
   (68,[36]), (24,[36, 6]), (27,[36, 7]), (11,[36, 13]),
   (4,[36, 9]), (26,[36, 1]), (3,[36, 37]), (517,[36, 19]),
   (26,[38, 4]), (300,[39, 6]), (16,[39, 25]), (3,[39, 12]),
   (42,[39, 8]), (397,[39, 1]), (84,[39, 30]), (37,[39, 40]),
   (410,[39, 16]), (11,[41, 4]), (135,[42, 4]), (3,[43, 29]),
   (10,[44, 6]), (27,[44, 25]), (43,[44, 9]), (37,[44, 45]),
   (1,[46, 25]), (140,[46, 13]), (70,[46, 45]), (81,[46, 37]),
   (687,[46, 15]), (217,[46, 30]), (357,[46, 2]), (524,[47]),
   (58,[47, 7]), (23,[47, 12]), (37,[47, 13]), (79,[47, 33]),
   (7,[47, 45]), (323,[47, 15]), (84,[47, 30]), (10,[47, 40]),
   (19,[47, 2]), (2,[48, 45]), (67,[48, 37]), (98,[48, 19]),
   (31,[49, 12]), (5,[49, 45]), (172,[49, 29]), (103,[50, 25]),
   (261,[50, 28]), (3,[50, 8]), (16,[50, 33]), (71,[50, 37]),
   (80,[50, 15]), (55,[50, 23]), (75,[50, 40]), (26,[50, 16]),
   (31,[51, 1]), (3,[52, 7]), (356,[52, 12]), (195,[52, 9]),
   (5,[52, 45]), (8,[52, 37]), (130,[52, 15]), (41,[52, 30]),
   (7,[53, 45]), (90,[53, 23]), (22,[54, 4]), (43,[55, 13]),
   (254,[55, 45]), (36,[55, 30]), (101,[55, 2]), (775,[56]),
   (3,[56, 25]), (20,[56, 13]), (99,[56, 37]), (771,[56, 15]),
   (285,[56, 30]), (356,[57, 12]), (51,[57, 23]), (12,[58, 1]),
   (92,[59, 12]), (25,[59, 23]), (4,[60, 12]), (23,[61, 12]),
   (90,[61, 33]), (74,[61, 14]), (144,[62, 34]), (6,[63, 25]),
   (258,[63, 19]), (3,[64, 30]), (21,[64, 2]), (441,[65]),
   (16,[65, 7]), (25,[65, 12]), (7,[65, 45]), (3,[65, 14]),
   (78,[65, 15]), (14,[65, 29]), (105,[65, 30]), (111,[65, 40]),
   (16,[65, 16]), (27,[66, 7, 4]), (18,[66, 33, 4]), (3,[66, 37, 4]),
   (5,[66, 34, 4]), (13,[66, 30, 4]), (11,[25, 25, 8]), (1,[25, 8, 8]),
   (7,[7, 45, 4]), (11,[25, 1, 4]), (7,[7, 15, 2]), (9,[7, 19, 16]),
   (1,[7, 23, 4]), (1,[25, 30, 4]), (1,[12, 13, 23]), (2,[12, 13, 4]),
   (6,[28, 8, 4]), (4,[28, 1, 4]), (1,[13, 13, 34]), (1,[13, 8, 4]),
   (1,[13, 33, 23]), (3,[13, 14, 4]), (1,[13, 15, 4]), (1,[13, 34, 4]),
   (20,[33, 45, 4]), (19,[9, 15, 4]), (16,[9, 23, 4]), (12,[45, 37, 4]),
   (8,[45, 19, 4]), (21,[45, 34, 4]), (3,[1, 34, 16]), (11,[45, 30, 4]),
   (153,[67, 25]), (23,[68, 16]), (370,[69, 30]), (291,[70, 25]),
   (76,[68, 7]), (204,[71, 37]), (33,[72, 16]), (82,[73, 12]),
   (36,[74, 30]), (1000,[75, 15]), (105,[76, 25]), (3,[77, 25])]⟩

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpppStage2.Weights
