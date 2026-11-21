module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage2
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for AB_EF/rmppmpmmmpLH. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage2.Weights

open IntervalCertificate Cover SignTrace
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[3]), ((1),[5])]

theorem factor0_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor0.eval phys := by
  unfold factor0
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor1 : Polynomial := [((-90749/85405),[]), ((40000/17081),[2])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : (90749/200000) ≤ physical a h b c e f X 2 := by
    have h := (hbox 2).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((-1),[1]), ((1),[4])]

theorem factor2_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor3 : Polynomial := [((200000/49271),[]), ((-200000/49271),[5])]

theorem factor3_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb : physical a h b c e f X 5 ≤ (1) := by
    have h := (hbox 5).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor4 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[1, 5])]

theorem factor4_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-74741/49271),[]), ((200000/49271),[0])]

theorem factor5_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb : (74741/200000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor6 : Polynomial := [((-148492/360537),[]), ((1000000/360537),[1])]

theorem factor6_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  have hb : (37123/250000) ≤ physical a h b c e f X 1 := by
    have h := (hbox 1).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor7 : Polynomial := [((907000/470129),[]), ((-1000000/470129),[3])]

theorem factor7_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  have hb : physical a h b c e f X 3 ≤ (907/1000) := by
    have h := (hbox 3).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor8 : Polynomial := [((144222/61721),[]), ((-500000/185163),[11])]

theorem factor8_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  have hb : physical a h b c e f X 11 ≤ (216333/250000) := by
    have h := (hbox 11).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor9 : Polynomial := [((-93/1000),[]), ((1),[0]), ((-1),[0, 8]), ((1),[3, 8]), ((-1),[9])]

theorem factor9_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((509029/360537),[]), ((-1000000/360537),[1])]

theorem factor10_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor10.eval phys := by
  unfold factor10
  have hb : physical a h b c e f X 1 ≤ (509029/1000000) := by
    have h := (hbox 1).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor11 : Polynomial := [((-148492/360537),[]), ((1000000/360537),[4])]

theorem factor11_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor11.eval phys := by
  unfold factor11
  have hb : (37123/250000) ≤ physical a h b c e f X 4 := by
    have h := (hbox 4).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor12 : Polynomial := [((659716/315665),[]), ((-200000/63133),[9])]

theorem factor12_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor12.eval phys := by
  unfold factor12
  have hb : physical a h b c e f X 9 ≤ (164929/250000) := by
    have h := (hbox 9).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor13 : Polynomial := [((-112013/114737),[]), ((250000/114737),[10])]

theorem factor13_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor13.eval phys := by
  unfold factor13
  have hb : (112013/250000) ≤ physical a h b c e f X 10 := by
    have h := (hbox 10).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor14 : Polynomial := [((-93/1000),[]), ((-1),[0]), ((1),[0, 10]), ((-1),[3, 10]), ((1),[11])]

theorem factor14_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((124012/49271),[]), ((-200000/49271),[0])]

theorem factor15_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor15.eval phys := by
  unfold factor15
  have hb : physical a h b c e f X 0 ≤ (31003/50000) := by
    have h := (hbox 0).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor16 : Polynomial := [((924619/441635),[]), ((-400000/88327),[8])]

theorem factor16_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor16.eval phys := by
  unfold factor16
  have hb : physical a h b c e f X 8 ≤ (924619/2000000) := by
    have h := (hbox 8).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor17 : Polynomial := [((-344051/315665),[]), ((200000/63133),[9])]

theorem factor17_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor17.eval phys := by
  unfold factor17
  have hb : (344051/1000000) ≤ physical a h b c e f X 9 := by
    have h := (hbox 9).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor18 : Polynomial := [((-93/1000),[]), ((-1),[0, 8]), ((1),[0, 10]), ((1),[8, 11]), ((-1),[9, 10])]

theorem factor18_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-150729/49271),[]), ((200000/49271),[5])]

theorem factor19_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor19.eval phys := by
  unfold factor19
  have hb : (150729/200000) ≤ physical a h b c e f X 5 := by
    have h := (hbox 5).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor20 : Polynomial := [((-482984/441635),[]), ((400000/88327),[8])]

theorem factor20_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor20.eval phys := by
  unfold factor20
  have hb : (60373/250000) ≤ physical a h b c e f X 8 := by
    have h := (hbox 8).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor21 : Polynomial := [((153/500),[]), ((-1),[1]), ((1),[1, 3]), ((-1),[3, 4])]

theorem factor21_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-93/1000),[]), ((-1),[1]), ((1),[1, 9]), ((-1),[4, 9]), ((1),[8])]

theorem factor22_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-82501/61721),[]), ((500000/185163),[11])]

theorem factor23_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor23.eval phys := by
  unfold factor23
  have hb : (247503/500000) ≤ physical a h b c e f X 11 := by
    have h := (hbox 11).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor24 : Polynomial := [((-93/1000),[]), ((-1),[1, 9]), ((1),[1, 11]), ((-1),[8, 11]), ((1),[9, 10])]

theorem factor24_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-436871/470129),[]), ((1000000/470129),[3])]

theorem factor25_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor25.eval phys := by
  unfold factor25
  have hb : (436871/1000000) ≤ physical a h b c e f X 3 := by
    have h := (hbox 3).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor26 : Polynomial := [((-93/1000),[]), ((1),[2]), ((-1),[2, 9]), ((1),[4, 9]), ((-1),[8])]

theorem factor26_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((226750/114737),[]), ((-250000/114737),[10])]

theorem factor27_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor27.eval phys := by
  unfold factor27
  have hb : physical a h b c e f X 10 ≤ (907/1000) := by
    have h := (hbox 10).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor28 : Polynomial := [((-93/1000),[]), ((-1),[2, 5]), ((1),[2, 9]), ((1),[5, 8])]

theorem factor28_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((509029/360537),[]), ((-1000000/360537),[4])]

theorem factor29_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor29.eval phys := by
  unfold factor29
  have hb : physical a h b c e f X 4 ≤ (509029/1000000) := by
    have h := (hbox 4).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor30 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[3, 10]), ((1),[4, 11]), ((-1),[10]), ((-1),[11])]

theorem factor30_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((-93/1000),[]), ((1),[3, 10]), ((1),[5]), ((-1),[5, 10]), ((-1),[11])]

theorem factor31_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-93/1000),[]), ((1),[3, 8]), ((-1),[3, 10]), ((-1),[8, 11]), ((-1),[9]), ((1),[9, 10]), ((1),[11])]

theorem factor32_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-93/1000),[]), ((1),[4, 5]), ((-1),[4, 11]), ((-1),[5, 10]), ((1),[10])]

theorem factor33_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((1),[0, 1]), ((-1),[0, 4]), ((-1),[1, 5]), ((1),[4, 5])]

theorem factor34_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor34.eval phys := by
  unfold factor34
  have hc := S.contact_orders.2.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor35 : Polynomial := [((-1),[2, 3]), ((1),[2, 5]), ((1),[3, 4]), ((-1),[4, 5])]

theorem factor35_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor35.eval phys := by
  unfold factor35
  have hc := S.central_quad_ceilings.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor36 : Polynomial := [((176154/85405),[]), ((-40000/17081),[2])]

theorem factor36_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor36.eval phys := by
  unfold factor36
  have hb : physical a h b c e f X 2 ≤ (88077/100000) := by
    have h := (hbox 2).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor37 : Polynomial := [((-3359701443/10000000000),[]), ((-386517/1000000),[1]), ((-21503/1000000),[1, 3]), ((93/1000),[1, 9]), ((20401/50000),[1, 11]), ((458943/1000000),[2]), ((59913/200000),[2, 3]), ((-39377/250000),[2, 9]), ((-347/500),[2, 11]), ((58439/250000),[3, 4]), ((-59913/200000),[3, 8]), ((-212253/1000000),[3, 10]), ((458943/1000000),[4, 9]), ((-620273/1000000),[4, 11]), ((-458943/1000000),[8]), ((347/500),[8, 11]), ((59913/200000),[9]), ((-347/500),[9, 10]), ((620273/1000000),[10]), ((212253/1000000),[11])]

theorem factor37_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor37.eval phys := by
  unfold factor37
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(114503/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(119253/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),false,(25051/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),false,(458943/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor38 : Polynomial := [((27616710723/100000000000),[]), ((448057/1000000),[0]), ((93/1000),[0, 1]), ((-93/1000),[0, 4]), ((-210623/250000),[0, 10]), ((-246353/1000000),[1]), ((88059/200000),[1, 3]), ((93/1000),[1, 5]), ((-189971/500000),[1, 11]), ((-88059/200000),[3, 4]), ((-93/1000),[4, 5]), ((189971/500000),[4, 11]), ((-448057/1000000),[5]), ((210623/250000),[5, 10]), ((-189971/500000),[10])]

theorem factor38_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor38.eval phys := by
  unfold factor38
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(189971/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(37123/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),false,(88059/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(37123/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor39 : Polynomial := [((18442821/31250000),[]), ((93/1000),[2]), ((-93/1000),[2, 3]), ((-93/1000),[2, 5]), ((93/1000),[2, 11]), ((-310137/500000),[3, 4]), ((291879/500000),[3, 10]), ((-83531/500000),[4, 5]), ((55021/62500),[4, 11]), ((-32379/250000),[5]), ((194789/500000),[5, 10]), ((-55021/62500),[10]), ((-291879/500000),[11])]

theorem factor39_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor39.eval phys := by
  unfold factor39
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(310137/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(83531/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(32379/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor40 : Polynomial := [((300624832561/500000000000),[]), ((83531/500000),[1]), ((108057/250000),[1, 3]), ((-69229/100000),[1, 11]), ((-16237/100000),[2]), ((-43863/100000),[2, 3]), ((347/500),[2, 11]), ((-329742073/500000000),[3, 4]), ((332943073/500000000),[3, 10]), ((332088073/500000000),[4, 11]), ((-332088073/500000000),[10]), ((-332943073/500000000),[11])]

theorem factor40_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor40.eval phys := by
  unfold factor40
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(83531/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),false,(332088073/500000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(16237/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(69229/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor41 : Polynomial := [((-51534475490949/500000000000000),[]), ((-12171/100000),[0, 2]), ((-93/1000),[0, 4]), ((30771/100000),[0, 8]), ((-236471/500000),[2]), ((12171/100000),[2, 3]), ((219653/500000),[2, 5]), ((8409/250000),[2, 9]), ((93/1000),[3, 4]), ((-30771/100000),[3, 8]), ((3898940719/5000000000),[4, 5]), ((-6263650719/5000000000),[4, 9]), ((-93/1000),[5]), ((-6095470719/5000000000),[5, 8]), ((6263650719/5000000000),[8]), ((30771/100000),[9])]

theorem factor41_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor41.eval phys := by
  unfold factor41
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(30771/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),false,(4363940719/5000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(12171/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(173153/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(189971/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor42 : Polynomial := [((-2235957455237919/10000000000000000),[]), ((41313/200000),[0]), ((-41313/200000),[0, 1]), ((347/500),[0, 8]), ((-347/500),[0, 10]), ((93/500),[1]), ((4113/200000),[1, 3]), ((173153/500000),[1, 9]), ((-173153/500000),[1, 11]), ((93/500),[3, 4]), ((509029/1000000),[3, 8]), ((-509029/1000000),[3, 10]), ((38306039063/50000000000),[4, 9]), ((-38306039063/50000000000),[4, 11]), ((-38306039063/50000000000),[8]), ((-4530110937/50000000000),[8, 11]), ((-509029/1000000),[9]), ((4530110937/50000000000),[9, 10]), ((38306039063/50000000000),[10]), ((509029/1000000),[11])]

theorem factor42_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor42.eval phys := by
  unfold factor42
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),false,(38306039063/50000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(22713/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(173153/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),false,(509029/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor43 : Polynomial := [((-1112895035237919/10000000000000000),[]), ((-22713/200000),[0, 1]), ((-93/1000),[0, 4]), ((59913/200000),[0, 8]), ((-93/1000),[0, 10]), ((93/500),[1]), ((22713/200000),[1, 3]), ((126653/500000),[1, 9]), ((-219653/500000),[1, 11]), ((93/1000),[3, 4]), ((-59913/200000),[3, 8]), ((93/1000),[3, 10]), ((42956039063/50000000000),[4, 9]), ((-33656039063/50000000000),[4, 11]), ((-42956039063/50000000000),[8]), ((55621339063/50000000000),[8, 11]), ((59913/200000),[9]), ((-55621339063/50000000000),[9, 10]), ((33656039063/50000000000),[10]), ((-93/1000),[11])]

theorem factor43_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor43.eval phys := by
  unfold factor43
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),false,(38306039063/50000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(22713/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(173153/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor44 : Polynomial := [((27616710723/100000000000),[]), ((448057/1000000),[0]), ((93/1000),[0, 1]), ((-93/1000),[0, 4]), ((-210623/250000),[0, 10]), ((-246353/1000000),[1]), ((88059/200000),[1, 3]), ((93/1000),[1, 5]), ((-189971/500000),[1, 11]), ((-88059/200000),[3, 4]), ((-93/1000),[4, 5]), ((189971/500000),[4, 11]), ((-448057/1000000),[5]), ((210623/250000),[5, 10]), ((-189971/500000),[10])]

theorem factor44_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor44.eval phys := by
  unfold factor44
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(189971/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(37123/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),false,(88059/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(37123/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor45 : Polynomial := [((-35770157487/100000000000),[]), ((-25051/50000),[1]), ((93/1000),[1, 3]), ((194789/500000),[1, 9]), ((318007/1000000),[1, 11]), ((551943/1000000),[2]), ((41313/200000),[2, 3]), ((-189627/250000),[2, 9]), ((-59913/200000),[2, 11]), ((123711/500000),[3, 4]), ((-453987/1000000),[3, 8]), ((-93/1000),[3, 10]), ((304521/1000000),[4, 9]), ((-25051/50000),[4, 11]), ((-304521/1000000),[8]), ((194789/500000),[8, 11]), ((453987/1000000),[9]), ((-194789/500000),[9, 10]), ((25051/50000),[10]), ((93/1000),[11])]

theorem factor45_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor45.eval phys := by
  unfold factor45
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(194789/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(77211/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),false,(458943/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),false,(25051/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor46 : Polynomial := [((-68825601003/200000000000),[]), ((-407/500),[1]), ((21471/100000),[1, 3]), ((59913/200000),[1, 5]), ((59929/100000),[1, 9]), ((458943/1000000),[2]), ((93/1000),[2, 3]), ((-39377/250000),[2, 5]), ((-347/500),[2, 9]), ((221631/1000000),[3, 4]), ((-436341/1000000),[3, 8]), ((458943/1000000),[4, 5]), ((-1035631/1000000),[4, 9]), ((93/1000),[5]), ((-347/500),[5, 8]), ((1035631/1000000),[8]), ((436341/1000000),[9])]

theorem factor46_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor46.eval phys := by
  unfold factor46
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(128631/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(30771/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),false,(458943/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor47 : Polynomial := [((-6549974211/250000000000),[]), ((-263637/500000),[0, 1]), ((93/1000),[0, 2]), ((149781/200000),[0, 8]), ((-221631/1000000),[0, 10]), ((93/1000),[1, 5]), ((147439/200000),[1, 9]), ((-209921/1000000),[1, 11]), ((-155903/500000),[2, 9]), ((62903/500000),[2, 11]), ((-155903/500000),[5, 8]), ((62903/500000),[5, 10]), ((-1171/100000),[8, 11]), ((1171/100000),[9, 10])]

theorem factor47_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor47.eval phys := by
  unfold factor47
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(155903/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(116921/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(128631/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(310137/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(62903/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor48 : Polynomial := [((300624832561/500000000000),[]), ((83531/500000),[1]), ((108057/250000),[1, 3]), ((-69229/100000),[1, 11]), ((-16237/100000),[2]), ((-43863/100000),[2, 3]), ((347/500),[2, 11]), ((-329742073/500000000),[3, 4]), ((332943073/500000000),[3, 10]), ((332088073/500000000),[4, 11]), ((-332088073/500000000),[10]), ((-332943073/500000000),[11])]

theorem factor48_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor48.eval phys := by
  unfold factor48
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(83531/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),false,(332088073/500000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(69229/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(16237/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor49 : Polynomial := [((-127000/429407),[]), ((1000000/429407),[13])]

theorem factor49_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor49.eval phys := by
  unfold factor49
  have hb : (127/1000) ≤ physical a h b c e f X 13 := by
    have h := (hbox 13).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor50 : Polynomial := [((-3771182829/50000000000),[]), ((-356637/500000),[1]), ((356637/500000),[1, 3]), ((69229/100000),[1, 5]), ((-69229/100000),[1, 11]), ((386249/500000),[2]), ((-386249/500000),[2, 3]), ((-347/500),[2, 5]), ((347/500),[2, 11]), ((7403/125000),[3, 4]), ((366139/500000),[3, 10]), ((-128631/1000000),[4, 5]), ((128631/1000000),[4, 11]), ((366139/500000),[5]), ((-601937/1000000),[5, 10]), ((-128631/1000000),[10]), ((-366139/500000),[11])]

theorem factor50_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor50.eval phys := by
  unfold factor50
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(128631/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(69229/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),false,(339749/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(310137/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(366139/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor51 : Polynomial := [((1003727781/5000000000),[]), ((-272899/1000000),[1]), ((399879/1000000),[1, 3]), ((93/1000),[1, 5]), ((93/1000),[1, 9]), ((-15649/50000),[1, 11]), ((-399879/1000000),[3, 4]), ((-448057/1000000),[3, 8]), ((924619/2000000),[3, 10]), ((-93/1000),[4, 5]), ((-93/1000),[4, 9]), ((15649/50000),[4, 11]), ((5701/400000),[5]), ((-78887/200000),[5, 8]), ((152073/400000),[5, 10]), ((93/1000),[8]), ((210623/250000),[8, 11]), ((448057/1000000),[9]), ((-210623/250000),[9, 10]), ((-15649/50000),[10]), ((-924619/2000000),[11])]

theorem factor51_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor51.eval phys := by
  unfold factor51
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(15649/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),false,(399879/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(37123/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),false,(125527/400000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor52 : Polynomial := [((16043032503/200000000000),[]), ((-4283/20000),[1]), ((84143/200000),[1, 3]), ((194789/500000),[1, 9]), ((-194789/500000),[1, 11]), ((-41313/200000),[2, 3]), ((-347/500),[2, 9]), ((347/500),[2, 11]), ((-4283/20000),[3, 4]), ((-305253/1000000),[3, 8]), ((305253/1000000),[3, 10]), ((-128631/1000000),[4, 9]), ((128631/1000000),[4, 11]), ((128631/1000000),[8]), ((-639/5000),[8, 11]), ((305253/1000000),[9]), ((639/5000),[9, 10]), ((-128631/1000000),[10]), ((-305253/1000000),[11])]

theorem factor52_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor52.eval phys := by
  unfold factor52
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(128631/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(22713/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(194789/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),false,(6143/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(305253/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor53 : Polynomial := [((-81951429/500000000),[]), ((-352669/1000000),[1]), ((93/1000),[1, 3]), ((538669/1000000),[1, 9]), ((-93/1000),[1, 11]), ((365943/1000000),[2]), ((93/1000),[2, 3]), ((-551943/1000000),[2, 9]), ((-93/1000),[2, 11]), ((119253/1000000),[3, 4]), ((-305253/1000000),[3, 8]), ((6637/500000),[4, 9]), ((-119253/1000000),[4, 11]), ((-6637/500000),[8]), ((305253/1000000),[8, 11]), ((305253/1000000),[9]), ((-305253/1000000),[9, 10]), ((119253/1000000),[10])]

theorem factor53_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor53.eval phys := by
  unfold factor53
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(305253/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),false,(458943/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),false,(445669/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(119253/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor54 : Polynomial := [((39918596050857/125000000000000),[]), ((-310137/500000),[1, 3]), ((-96863/500000),[1, 5]), ((907/1000),[1, 11]), ((167763/500000),[2, 3]), ((139416061/250000000),[2, 5]), ((-246547561/250000000),[2, 11]), ((-128631/1000000),[3, 10]), ((-413379/1000000),[5]), ((12360189/250000000),[5, 10]), ((128631/1000000),[11])]

theorem factor54_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor54.eval phys := by
  unfold factor54
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(167763/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(128631/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),false,(246547561/250000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(310137/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor55 : Polynomial := [((556407/429407),[]), ((-1000000/429407),[13])]

theorem factor55_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor55.eval phys := by
  unfold factor55
  have hb : physical a h b c e f X 13 ≤ (556407/1000000) := by
    have h := (hbox 13).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor56 : Polynomial := [((-43378825527/200000000000),[]), ((-21471/100000),[0]), ((59913/200000),[0, 2]), ((407/500),[0, 4]), ((-59929/100000),[0, 8]), ((-93/1000),[2]), ((22673/200000),[2, 3]), ((3297/125000),[2, 5]), ((-173153/500000),[2, 9]), ((209921/1000000),[3, 4]), ((-424631/1000000),[3, 8]), ((-93/1000),[4, 5]), ((-1023921/1000000),[4, 9]), ((22673/200000),[5]), ((-173153/500000),[5, 8]), ((1023921/1000000),[8]), ((424631/1000000),[9])]

theorem factor56_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor56.eval phys := by
  unfold factor56
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(173153/500000)⟩ : Endpoint) (by decide +kernel)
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
    (⟨areaIndex (3,4,7),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(116921/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(22673/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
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
    (⟨areaIndex (2,4,5),true,(30771/100000)⟩ : Endpoint) (by decide +kernel)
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

def factor57 : Polynomial := [((-39159146753083/125000000000000),[]), ((59913/200000),[0]), ((93/500),[0, 1]), ((223297561/250000000),[0, 4]), ((-269797561/250000000),[0, 10]), ((143471/500000),[1]), ((80153/500000),[1, 3]), ((-80153/500000),[1, 5]), ((-236471/500000),[1, 11]), ((155903/500000),[3, 4]), ((-37123/250000),[3, 10]), ((-155903/500000),[4, 5]), ((-151562061/250000000),[4, 11]), ((4811/200000),[5]), ((37123/250000),[5, 10]), ((151562061/250000000),[10]), ((37123/250000),[11])]

theorem factor57_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor57.eval phys := by
  unfold factor57
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(37123/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(189971/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(80153/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),false,(246547561/250000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(155903/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor58 : Polynomial := [((-3359701443/10000000000),[]), ((-386517/1000000),[1]), ((-21503/1000000),[1, 3]), ((93/1000),[1, 9]), ((20401/50000),[1, 11]), ((458943/1000000),[2]), ((59913/200000),[2, 3]), ((-39377/250000),[2, 9]), ((-347/500),[2, 11]), ((58439/250000),[3, 4]), ((-59913/200000),[3, 8]), ((-212253/1000000),[3, 10]), ((458943/1000000),[4, 9]), ((-620273/1000000),[4, 11]), ((-458943/1000000),[8]), ((347/500),[8, 11]), ((59913/200000),[9]), ((-347/500),[9, 10]), ((620273/1000000),[10]), ((212253/1000000),[11])]

theorem factor58_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor58.eval phys := by
  unfold factor58
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(114503/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(119253/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),false,(25051/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),false,(458943/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor59 : Polynomial := [((35282552743/100000000000),[]), ((-6143/20000),[1]), ((6143/20000),[1, 3]), ((148289/500000),[1, 9]), ((-90013/1000000),[1, 11]), ((93/1000),[2]), ((-93/1000),[2, 3]), ((-601/1000),[2, 9]), ((78887/200000),[2, 11]), ((-526949/1000000),[3, 4]), ((-77211/500000),[3, 8]), ((467221/1000000),[3, 10]), ((-77211/500000),[4, 9]), ((467221/1000000),[4, 11]), ((77211/500000),[8]), ((-152211/500000),[8, 11]), ((77211/500000),[9]), ((152211/500000),[9, 10]), ((-467221/1000000),[10]), ((-467221/1000000),[11])]

theorem factor59_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor59.eval phys := by
  unfold factor59
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),false,(467221/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),false,(6143/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(194789/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(77211/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(59913/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor60 : Polynomial := [((-6549974211/250000000000),[]), ((-263637/500000),[0, 1]), ((93/1000),[0, 2]), ((149781/200000),[0, 8]), ((-221631/1000000),[0, 10]), ((93/1000),[1, 5]), ((147439/200000),[1, 9]), ((-209921/1000000),[1, 11]), ((-155903/500000),[2, 9]), ((62903/500000),[2, 11]), ((-155903/500000),[5, 8]), ((62903/500000),[5, 10]), ((-1171/100000),[8, 11]), ((1171/100000),[9, 10])]

theorem factor60_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor60.eval phys := by
  unfold factor60
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(62903/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(310137/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(116921/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(128631/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(155903/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ ([] : IntervalCertificate.Polynomial).eval phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical]
    ring_nf
    exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60],
  [(6000,[0, 1]), (11635,[2, 3]), (1767,[4, 5]), (90,[4, 6]),
   (35608,[4, 7]), (11721,[4, 8]), (6192,[9, 10]), (2720,[9, 11]),
   (4973,[9, 12]), (47518,[9, 13]), (15800,[14]), (2037,[14, 15]),
   (17638,[14, 1]), (3176,[14, 7]), (239,[14, 3]), (11375,[14, 16]),
   (20886,[14, 17]), (11860,[18, 15]), (5817,[18, 10]), (919,[18, 1]),
   (4128,[18, 7]), (8804,[18, 19]), (4786,[18, 20]), (12013,[21, 5]),
   (7876,[21, 6]), (7356,[21, 1]), (15776,[21, 7]), (5504,[21, 20]),
   (11968,[22, 15]), (5703,[22, 10]), (6750,[22, 7]), (319,[22, 11]),
   (28787,[22, 19]), (1511,[22, 13]), (27913,[22, 23]), (81033,[24]),
   (20413,[24, 15]), (6738,[24, 10]), (5035,[24, 1]), (3737,[24, 25]),
   (2840,[24, 11]), (10150,[24, 19]), (1549,[24, 20]), (3571,[24, 23]),
   (45046,[26]), (12624,[26, 5]), (4587,[26, 6]), (6091,[26, 1]),
   (14771,[26, 25]), (319,[26, 11]), (38012,[26, 19]), (1992,[26, 20]),
   (20247,[26, 12]), (2105,[26, 27]), (13576,[26, 23]), (94587,[28]),
   (10164,[28, 5]), (8313,[28, 6]), (7823,[28, 1]), (513,[28, 7]),
   (6007,[28, 29]), (7427,[28, 3]), (90,[28, 20]), (19704,[28, 12]),
   (41959,[28, 27]), (11640,[28, 8]), (10617,[30, 8]), (40090,[31]),
   (4848,[31, 15]), (7954,[31, 10]), (45637,[31, 1]), (16122,[31, 7]),
   (995,[31, 19]), (51299,[31, 16]), (18824,[31, 17]), (100000,[32]),
   (13592,[32, 15]), (9962,[32, 10]), (21034,[32, 1]), (10563,[32, 7]),
   (9598,[32, 3]), (5754,[32, 16]), (11541,[32, 8]), (3919,[33, 15]),
   (7977,[33, 6]), (563,[33, 1]), (19422,[33, 25]), (995,[33, 3]),
   (7860,[33, 12]), (3115,[34, 15]), (3206,[34, 3]), (903,[35, 5]),
   (7977,[35, 6]), (7707,[35, 1]), (1222,[35, 7]), (9113,[35, 3]),
   (995,[35, 17]), (696,[35, 23]), (516,[5, 5, 29]), (87,[5, 5, 27]),
   (103,[5, 6, 10]), (15,[5, 6, 36]), (4297,[5, 6, 7]), (91,[5, 6, 29]),
   (80,[5, 6, 3]), (249,[5, 6, 12]), (22,[5, 1, 36]), (639,[5, 1, 27]),
   (980,[5, 7, 16]), (40,[5, 11, 3]), (74,[5, 3, 20]), (1061,[6, 6, 7]),
   (3091,[6, 7, 7]), (12,[6, 7, 29]), (5032,[6, 7, 3]), (2188,[6, 7, 16]),
   (33,[6, 7, 13]), (812,[6, 7, 8]), (167,[10, 3, 16]), (71,[6, 19, 8]),
   (1487,[1, 36, 7]), (369,[1, 7, 7]), (1395,[36, 7, 3]), (727,[1, 7, 20]),
   (1141,[1, 7, 12]), (21,[1, 11, 8]), (689,[36, 3, 16]), (419,[36, 3, 8]),
   (1488,[7, 7, 29]), (399,[7, 7, 20]), (1158,[7, 29, 3]), (237,[7, 29, 8]),
   (719,[7, 3, 16]), (34,[7, 3, 27]), (12646,[37, 16]), (8374,[38, 15]),
   (26381,[39, 15]), (14485,[40, 20]), (16162,[41, 12]), (8208,[42, 15]),
   (20576,[43, 15]), (24790,[44, 17]), (17115,[45, 3]), (14717,[44, 1]),
   (10702,[46, 3]), (2752,[47, 20]), (3535,[48, 5]), (23832,[45, 8]),
   (2009,[42, 20]), (63479,[44, 49]), (37338,[38, 16]), (167,[50, 36]),
   (14802,[51, 36]), (10287,[52, 8]), (10989,[43, 10]), (1846,[53, 1]),
   (5115,[52, 3]), (467,[54, 6]), (63479,[38, 55]), (2220,[56, 16]),
   (6768,[57, 7]), (3644,[58, 6]), (14807,[45, 7]), (18083,[59, 3]),
   (2284,[60, 1])]⟩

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
   factor60_nonneg S hbox hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage2.Weights
