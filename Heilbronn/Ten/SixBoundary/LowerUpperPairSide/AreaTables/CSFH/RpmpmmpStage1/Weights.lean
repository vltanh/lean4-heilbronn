module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for CS_FH/rpmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage1.Weights

open IntervalCertificate Cover SignTrace
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-6387/50000),[]), ((1),[0])]

theorem factor0_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor0.eval phys := by
  unfold factor0
  have hb : (6387/50000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor1 : Polynomial := [((703547/1000000),[]), ((-1),[4])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : physical a h b c e f X 4 ≤ (703547/1000000) := by
    have h := (hbox 4).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((418499/500000),[]), ((-1),[8])]

theorem factor2_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  have hb : physical a h b c e f X 8 ≤ (418499/500000) := by
    have h := (hbox 8).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor3 : Polynomial := [((-205521/500000),[]), ((1),[2])]

theorem factor3_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb : (205521/500000) ≤ physical a h b c e f X 2 := by
    have h := (hbox 2).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor4 : Polynomial := [((1),[]), ((-1),[5])]

theorem factor4_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  have hb : physical a h b c e f X 5 ≤ (1) := by
    have h := (hbox 5).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor5 : Polynomial := [((-83279/200000),[]), ((1),[3])]

theorem factor5_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb : (83279/200000) ≤ physical a h b c e f X 3 := by
    have h := (hbox 3).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor6 : Polynomial := [((-205521/500000),[]), ((1),[4])]

theorem factor6_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  have hb : (205521/500000) ≤ physical a h b c e f X 4 := by
    have h := (hbox 4).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor7 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor7_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor8 : Polynomial := [((182551/500000),[]), ((-1),[0])]

theorem factor8_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  have hb : physical a h b c e f X 0 ≤ (182551/500000) := by
    have h := (hbox 0).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor9 : Polynomial := [((682291/1000000),[]), ((-1),[3])]

theorem factor9_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor9.eval phys := by
  unfold factor9
  have hb : physical a h b c e f X 3 ≤ (682291/1000000) := by
    have h := (hbox 3).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor10 : Polynomial := [((12653/20000),[]), ((-1),[9])]

theorem factor10_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor10.eval phys := by
  unfold factor10
  have hb : physical a h b c e f X 9 ≤ (12653/20000) := by
    have h := (hbox 9).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor11 : Polynomial := [((61939/125000),[]), ((-1),[13])]

theorem factor11_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor11.eval phys := by
  unfold factor11
  have hb : physical a h b c e f X 13 ≤ (61939/125000) := by
    have h := (hbox 13).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor12 : Polynomial := [((-186/721),[]), ((-1),[0]), ((1),[5])]

theorem factor12_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor12.eval phys := by
  unfold factor12
  have hd := Bracket.read_sound hs (b := (0,4,8)) (sg := true) (by decide +kernel)
  have hc := S.left_wing_span 2 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor13 : Polynomial := [((1),[]), ((-1),[12])]

theorem factor13_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor13.eval phys := by
  unfold factor13
  have hb : physical a h b c e f X 12 ≤ (1) := by
    have h := (hbox 12).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor14 : Polynomial := [((-26491/125000),[]), ((-1),[0, 10]), ((1),[5, 10])]

theorem factor14_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(26491/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-705039/1000000),[]), ((1),[3, 4]), ((-1),[3, 10]), ((-1),[4, 11]), ((1),[10]), ((1),[11])]

theorem factor15_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),false,(294961/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((106919/250000),[]), ((1),[0, 10]), ((-1),[5, 10])]

theorem factor16_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),false,(106919/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((430331/500000),[]), ((-1),[3, 4]), ((1),[3, 10]), ((1),[4, 11]), ((-1),[10]), ((-1),[11])]

theorem factor17_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(69669/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-96747/200000),[]), ((-1),[0]), ((1),[0, 10]), ((-1),[3, 10]), ((1),[11])]

theorem factor18_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(96747/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-93/1000),[]), ((1),[4, 5]), ((-1),[4, 11]), ((-1),[5, 10]), ((1),[10])]

theorem factor19_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((404173/500000),[]), ((-1),[3, 4]), ((1),[3, 8]), ((1),[4, 9]), ((-1),[8]), ((-1),[9])]

theorem factor20_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(95827/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-125437/1000000),[]), ((-1),[0, 2]), ((1),[0, 12]), ((1),[2, 13])]

theorem factor21_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),true,(125437/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-93/1000),[]), ((-1),[3, 8]), ((1),[3, 12]), ((1),[8, 13]), ((1),[9]), ((-1),[9, 12]), ((-1),[13])]

theorem factor22_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-205521/500000),[]), ((-1),[0, 2]), ((1),[0, 4]), ((1),[2])]

theorem factor23_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(205521/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-93/1000),[]), ((-1),[5, 8]), ((1),[5, 12]), ((1),[8, 13]), ((-1),[9, 12])]

theorem factor24_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-24638932851/100000000000),[]), ((1),[0]), ((-1),[0, 2]), ((1),[2, 3])]

theorem factor25_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(24638932851/100000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((-375443/1000000),[]), ((1),[4, 5]), ((-1),[4, 13]), ((-1),[5, 12]), ((1),[12])]

theorem factor26_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(375443/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((-6737/40000),[]), ((-1),[0, 2]), ((1),[0, 8]), ((1),[2, 9])]

theorem factor27_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(6737/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((-230103/1000000),[]), ((-1),[2, 5]), ((1),[2, 9]), ((1),[5, 8])]

theorem factor28_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(230103/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-150933/1000000),[]), ((1),[0]), ((-1),[0, 12]), ((1),[3, 12]), ((-1),[13])]

theorem factor29_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(150933/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((-35229/250000),[]), ((-1),[2, 9]), ((1),[2, 13]), ((-1),[8, 13]), ((1),[9, 12])]

theorem factor30_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(35229/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((43613/50000),[]), ((1),[0]), ((-1),[5])]

theorem factor31_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),false,(43613/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-18537/40000),[]), ((-1),[2, 5]), ((1),[2, 13]), ((1),[5, 12])]

theorem factor32_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(18537/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-93/1000),[]), ((-1),[0]), ((1),[0, 8]), ((-1),[3, 8]), ((1),[9])]

theorem factor33_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((-115121/1000000),[]), ((1),[2, 3]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[9])]

theorem factor34_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(115121/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((436111708631/500000000000),[]), ((-1),[0, 4]), ((1),[0, 12]), ((1),[4, 13]), ((-1),[12])]

theorem factor35_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),false,(436111708631/500000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((469509/1000000),[]), ((-1),[0, 4]), ((1),[0, 8]), ((1),[4, 9]), ((-1),[8])]

theorem factor36_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),false,(469509/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((-93/1000),[]), ((-1),[2]), ((1),[2, 9]), ((-1),[4, 9]), ((1),[8])]

theorem factor37_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((-354497/500000),[]), ((-1),[0, 12]), ((1),[5, 12])]

theorem factor38_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(354497/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((-103657/250000),[]), ((-1),[2]), ((1),[2, 13]), ((-1),[4, 13]), ((1),[12])]

theorem factor39_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(103657/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((304697/500000),[]), ((1),[0, 8]), ((-1),[5, 8])]

theorem factor40_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor40.eval phys := by
  unfold factor40
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),false,(304697/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor41 : Polynomial := [((600777/1000000),[]), ((-1),[2]), ((1),[2, 5]), ((-1),[4, 5])]

theorem factor41_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(600777/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor42 : Polynomial := [((83283/250000),[]), ((-1),[0, 8]), ((1),[0, 12]), ((1),[8, 13]), ((-1),[9, 12])]

theorem factor42_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),false,(83283/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor43 : Polynomial := [((168721/250000),[]), ((-1),[3, 4]), ((1),[4, 5]), ((-1),[5])]

theorem factor43_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor43.eval phys := by
  unfold factor43
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(81279/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor44 : Polynomial := [((228723/500000),[]), ((-1),[4, 5]), ((1),[4, 9]), ((1),[5, 8]), ((-1),[8])]

theorem factor44_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor44.eval phys := by
  unfold factor44
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),false,(228723/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor45 : Polynomial := [((-1),[3, 4, 4, 5]), ((1),[3, 4, 4, 9]), ((1),[3, 4, 5, 8]), ((-1),[3, 4, 8]), ((1023/1000),[3, 8]), ((1),[4, 4, 5, 5]), ((-1),[4, 4, 5, 9]), ((-23/1000),[4, 5]), ((-1),[4, 5, 5]), ((-1),[4, 5, 5, 8]), ((1),[4, 5, 8]), ((1),[4, 5, 9]), ((23/1000),[4, 9]), ((1023/1000),[5]), ((1),[5, 5, 8]), ((-2),[5, 8]), ((-23/1000),[8]), ((-1023/1000),[9])]

theorem factor45_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor45.eval phys := by
  unfold factor45
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
     OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  nlinarith only [hc]

def factor46 : Polynomial := [((-1),[3, 4, 4, 5]), ((1),[3, 4, 4, 9]), ((1),[3, 4, 5, 8]), ((-1),[3, 4, 8]), ((1023/1000),[3, 8]), ((1),[4, 4, 5, 5]), ((-1),[4, 4, 5, 9]), ((-23/1000),[4, 5]), ((-1),[4, 5, 5]), ((-1),[4, 5, 5, 8]), ((1),[4, 5, 8]), ((1),[4, 5, 9]), ((23/1000),[4, 9]), ((1023/1000),[5]), ((1),[5, 5, 8]), ((-2),[5, 8]), ((-23/1000),[8]), ((-1023/1000),[9])]

theorem factor46_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor46.eval phys := by
  unfold factor46
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
     OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  nlinarith only [hc]

def factor47 : Polynomial := [((-1),[0, 2]), ((1),[0, 4]), ((1),[2, 5]), ((-1),[4, 5])]

theorem factor47_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor47.eval phys := by
  unfold factor47
  have hc := S.contact_orders.2.2.2
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor48 : Polynomial := [((-330451/500000),[]), ((1),[3, 4]), ((-1),[3, 8]), ((-1),[4, 9]), ((1),[8]), ((1),[9])]

theorem factor48_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor48.eval phys := by
  unfold factor48
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),false,(169549/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor49 : Polynomial := [((92495719/195312500),[]), ((1),[0, 2]), ((-1),[0, 12]), ((-1),[2, 13])]

theorem factor49_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor49.eval phys := by
  unfold factor49
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),false,(92495719/195312500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor50 : Polynomial := [((40771196993/50000000000),[]), ((1),[0, 2]), ((-1),[0, 4]), ((-1),[2])]

theorem factor50_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor50.eval phys := by
  unfold factor50
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),false,(40771196993/50000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor51 : Polynomial := [((-31023/100000),[]), ((1),[0, 4]), ((-1),[0, 8]), ((-1),[4, 9]), ((1),[8])]

theorem factor51_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor51.eval phys := by
  unfold factor51
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(31023/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor52 : Polynomial := [((43613/50000),[]), ((1),[0, 12]), ((-1),[5, 12])]

theorem factor52_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor52.eval phys := by
  unfold factor52
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),false,(43613/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor53 : Polynomial := [((294479/500000),[]), ((1),[2]), ((-1),[2, 13]), ((1),[4, 13]), ((-1),[12])]

theorem factor53_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor53.eval phys := by
  unfold factor53
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),false,(294479/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor54 : Polynomial := [((-446883/1000000),[]), ((-1),[0, 8]), ((1),[5, 8])]

theorem factor54_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor54.eval phys := by
  unfold factor54
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(446883/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor55 : Polynomial := [((-84933/500000),[]), ((1),[0, 8]), ((-1),[0, 12]), ((-1),[8, 13]), ((1),[9, 12])]

theorem factor55_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor55.eval phys := by
  unfold factor55
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(84933/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor56 : Polynomial := [((-519039776079/1000000000000),[]), ((1),[3, 4]), ((-1),[4, 5]), ((1),[5])]

theorem factor56_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor56.eval phys := by
  unfold factor56
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),false,(480960223921/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor57 : Polynomial := [((16483/50000),[]), ((-1),[3, 8]), ((-1),[5]), ((1),[5, 8]), ((1),[9])]

theorem factor57_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor57.eval phys := by
  unfold factor57
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),false,(16483/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor58 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[0, 2])]

theorem factor58_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor58.eval phys := by
  unfold factor58
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor59 : Polynomial := [((-1),[2]), ((1),[2, 13]), ((-1),[4, 13]), ((1),[12])]

theorem factor59_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor59.eval phys := by
  unfold factor59
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(103657/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor60 : Polynomial := [((-93/1000),[]), ((-1),[0, 4]), ((1),[0, 10]), ((1),[4, 11]), ((-1),[10])]

theorem factor60_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor60.eval phys := by
  unfold factor60
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor61 : Polynomial := [((-93/1000),[]), ((-1),[3, 10]), ((-1),[5]), ((1),[5, 10]), ((1),[11])]

theorem factor61_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor61.eval phys := by
  unfold factor61
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor62 : Polynomial := [((-1),[3, 10]), ((-1),[5]), ((1),[5, 10]), ((1),[11])]

theorem factor62_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor62.eval phys := by
  unfold factor62
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60, .physical 61, .physical 62],
  [(900000000000,[0, 1]), (1200000000000,[0, 2]), (600000000000,[3, 4]), (2500000000000,[5, 6]),
   (4000000000000,[6, 4]), (1200000000000,[4, 2]), (3100000000000,[7, 8]), (1800000000000,[7, 9]),
   (1100000000000,[7, 10]), (200000000000,[7, 11]), (400000000000,[12, 13]), (7400000000000,[14, 15]),
   (2600000000000,[16, 17]), (10000000000000,[18, 19]), (2000000000000,[20, 21]), (2000000000000,[22, 23]),
   (100000000000,[24, 25]), (1000000000000,[24, 23]), (800000000000,[26, 27]), (100000000000,[28, 29]),
   (100000000000,[30, 31]), (100000000000,[32, 33]), (2000000000000,[34, 35]), (800000000000,[32, 36]),
   (1000000000000,[37, 38]), (200000000000,[39, 40]), (200000000000,[41, 42]), (4100000000000,[43, 44]),
   (1300000000000,[45]), (2800000000000,[46]), (900000000000,[47]), (44990200000,[16]),
   (19775200000,[17]), (30000000000,[18]), (10937350000000,[19]), (13526000000,[48]),
   (16692000000,[49]), (822084000000,[22]), (21000000000,[50]), (435680932851,[24]),
   (9300000000,[25]), (34740000000,[26]), (354400000,[27]), (15093300000,[28]),
   (23010300000,[29]), (12774000000,[30]), (14091600000,[31]), (33692800000,[32]),
   (2146342500000,[33]), (55553165476,[34]), (30242000000,[35]), (29260000000,[51]),
   (4008994000000,[37]), (7000000000,[52]), (21878800000,[53]), (17074400000,[54]),
   (33373600000,[41]), (20155400000,[55]), (11128600000,[56]), (3075600000,[44]),
   (29900000000,[57]), (3000000000000,[58]), (2000000000000,[33, 59]), (186000000000,[39]),
   (3400000000000,[60]), (3600000000000,[61]), (10000000000000,[60, 62]), (930000000000,[61])]⟩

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
   factor62_nonneg S hbox hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage1.Weights
