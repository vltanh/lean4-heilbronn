module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage2
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for SE_HA/rmpmmmpmmpLLmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage2.Weights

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

def factor1 : Polynomial := [((-21139/57412),[]), ((50000/14353),[1])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : (21139/200000) ≤ physical a h b c e f X 1 := by
    have h := (hbox 1).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((35705/22379),[]), ((-1000000/246169),[4])]

theorem factor2_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  have hb : physical a h b c e f X 4 ≤ (78551/200000) := by
    have h := (hbox 4).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor3 : Polynomial := [((866169/137005),[]), ((-200000/27401),[8])]

theorem factor3_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb : physical a h b c e f X 8 ≤ (866169/1000000) := by
    have h := (hbox 8).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[1]), ((1),[4])]

theorem factor4_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor5 : Polynomial := [((377123/257260),[]), ((-50000/12863),[0])]

theorem factor5_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb : physical a h b c e f X 0 ≤ (377123/1000000) := by
    have h := (hbox 0).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor6 : Polynomial := [((-21139/200000),[]), ((1),[1])]

theorem factor6_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := S.contact_band_bounds (eLo := (368283/500000)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor7 : Polynomial := [((500000/63711),[]), ((-500000/63711),[12])]

theorem factor7_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  have hb : physical a h b c e f X 12 ≤ (1) := by
    have h := (hbox 12).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor8 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[1, 5])]

theorem factor8_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-347/500),[]), ((-1),[0, 2]), ((1),[0, 4]), ((1),[2])]

theorem factor9_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((78551/57412),[]), ((-50000/14353),[1])]

theorem factor10_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor10.eval phys := by
  unfold factor10
  have hb : physical a h b c e f X 1 ≤ (78551/200000) := by
    have h := (hbox 1).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor11 : Polynomial := [((453500/85217),[]), ((-500000/85217),[3])]

theorem factor11_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor11.eval phys := by
  unfold factor11
  have hb : physical a h b c e f X 3 ≤ (907/1000) := by
    have h := (hbox 3).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor12 : Polynomial := [((-819843/180157),[]), ((1000000/180157),[5])]

theorem factor12_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor12.eval phys := by
  unfold factor12
  have hb : (819843/1000000) ≤ physical a h b c e f X 5 := by
    have h := (hbox 5).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor13 : Polynomial := [((-215305/374708),[]), ((250000/93677),[10])]

theorem factor13_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor13.eval phys := by
  unfold factor13
  have hb : (43061/200000) ≤ physical a h b c e f X 10 := by
    have h := (hbox 10).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor14 : Polynomial := [((769555/363329),[]), ((-1000000/363329),[11])]

theorem factor14_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor14.eval phys := by
  unfold factor14
  have hb : physical a h b c e f X 11 ≤ (153911/200000) := by
    have h := (hbox 11).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor15 : Polynomial := [((-93/1000),[]), ((-1),[0]), ((1),[0, 10]), ((-1),[3, 10]), ((1),[11])]

theorem factor15_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-119863/257260),[]), ((50000/12863),[0])]

theorem factor16_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor16.eval phys := by
  unfold factor16
  have hb : (119863/1000000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor17 : Polynomial := [((881577/146552),[]), ((-125000/18319),[2])]

theorem factor17_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor17.eval phys := by
  unfold factor17
  have hb : physical a h b c e f X 2 ≤ (881577/1000000) := by
    have h := (hbox 2).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor18 : Polynomial := [((-93/1000),[]), ((-1),[1, 3]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[9])]

theorem factor18_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-368283/85217),[]), ((500000/85217),[3])]

theorem factor19_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor19.eval phys := by
  unfold factor19
  have hb : (368283/500000) ≤ physical a h b c e f X 3 := by
    have h := (hbox 3).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor20 : Polynomial := [((-729164/137005),[]), ((200000/27401),[8])]

theorem factor20_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor20.eval phys := by
  unfold factor20
  have hb : (182291/250000) ≤ physical a h b c e f X 8 := by
    have h := (hbox 8).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor21 : Polynomial := [((-352397/314881),[]), ((1000000/314881),[9])]

theorem factor21_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor21.eval phys := by
  unfold factor21
  have hb : (352397/1000000) ≤ physical a h b c e f X 9 := by
    have h := (hbox 9).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor22 : Polynomial := [((-93/1000),[]), ((-1),[1]), ((1),[1, 11]), ((-1),[4, 11]), ((1),[10])]

theorem factor22_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-347/500),[]), ((-1),[1, 5]), ((1),[1, 9]), ((1),[5, 8])]

theorem factor23_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-735025/146552),[]), ((125000/18319),[2])]

theorem factor24_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor24.eval phys := by
  unfold factor24
  have hb : (29401/40000) ≤ physical a h b c e f X 2 := by
    have h := (hbox 2).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor25 : Polynomial := [((590013/374708),[]), ((-250000/93677),[10])]

theorem factor25_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor25.eval phys := by
  unfold factor25
  have hb : physical a h b c e f X 10 ≤ (590013/1000000) := by
    have h := (hbox 10).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor26 : Polynomial := [((414383/500000),[]), ((1),[1, 5]), ((-1),[1, 9]), ((-1),[5, 8])]

theorem factor26_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),false,(414383/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((907/1000),[]), ((-1),[2, 3]), ((1),[2, 5]), ((-1),[5])]

theorem factor27_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((-93/1000),[]), ((1),[2, 3]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[9])]

theorem factor28_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-93/1000),[]), ((-1),[2, 3]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[13])]

theorem factor29_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((-279/1000),[]), ((1),[2]), ((-1),[2, 5]), ((1),[4, 5])]

theorem factor30_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((-13326/22379),[]), ((1000000/246169),[4])]

theorem factor31_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor31.eval phys := by
  unfold factor31
  have hb : (73293/500000) ≤ physical a h b c e f X 4 := by
    have h := (hbox 4).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor32 : Polynomial := [((-93/1000),[]), ((1),[2]), ((-1),[2, 11]), ((1),[4, 11]), ((-1),[10])]

theorem factor32_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-93/1000),[]), ((-1),[2, 5]), ((1),[2, 11]), ((1),[5, 10])]

theorem factor33_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((667278/314881),[]), ((-1000000/314881),[9])]

theorem factor34_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor34.eval phys := by
  unfold factor34
  have hb : physical a h b c e f X 9 ≤ (333639/500000) := by
    have h := (hbox 9).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor35 : Polynomial := [((-436289/63711),[]), ((500000/63711),[12])]

theorem factor35_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor35.eval phys := by
  unfold factor35
  have hb : (436289/500000) ≤ physical a h b c e f X 12 := by
    have h := (hbox 12).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor36 : Polynomial := [((-93/1000),[]), ((-1),[2, 9]), ((1),[2, 13]), ((-1),[8, 13]), ((1),[9, 12])]

theorem factor36_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((907/1000),[]), ((-1),[3, 4]), ((1),[4, 5]), ((-1),[5])]

theorem factor37_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((-93/1000),[]), ((-1),[3, 8]), ((1),[3, 12]), ((1),[8, 13]), ((1),[9]), ((-1),[9, 12]), ((-1),[13])]

theorem factor38_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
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

def factor40 : Polynomial := [((-93/1000),[]), ((-1),[4, 9]), ((1),[4, 13]), ((1),[8]), ((-1),[8, 13]), ((1),[9, 12]), ((-1),[12])]

theorem factor40_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor40.eval phys := by
  unfold factor40
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor41 : Polynomial := [((-93/1000),[]), ((-1),[5, 10]), ((1),[5, 12]), ((1),[10, 13]), ((-1),[11, 12])]

theorem factor41_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor42 : Polynomial := [((-108767/1000000),[]), ((1),[8, 11]), ((-1),[8, 13]), ((-1),[9, 10]), ((1),[9, 12]), ((1),[10, 13]), ((-1),[11, 12])]

theorem factor42_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(108767/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor43 : Polynomial := [((32/125),[]), ((-1),[0, 1]), ((1),[0, 4]), ((1),[1, 3]), ((-1),[3, 4])]

theorem factor43_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor43.eval phys := by
  unfold factor43
  have hc := S.domain.quad_checked hs (q := (0,1,3,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor44 : Polynomial := [((-449/1000),[]), ((1),[0]), ((-1),[0, 1]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[9])]

theorem factor44_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor44.eval phys := by
  unfold factor44
  have hc := S.domain.quad_checked hs (q := (0,1,7,3)) (ps := [6]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor45 : Polynomial := [((-449/1000),[]), ((-1),[0, 1]), ((1),[0, 10]), ((1),[1, 9]), ((1),[8, 11]), ((-1),[9, 10])]

theorem factor45_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor45.eval phys := by
  unfold factor45
  have hc := S.domain.quad_checked hs (q := (0,1,7,8)) (ps := [6]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor46 : Polynomial := [((1000000/180157),[]), ((-1000000/180157),[5])]

theorem factor46_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor46.eval phys := by
  unfold factor46
  have hb : physical a h b c e f X 5 ≤ (1) := by
    have h := (hbox 5).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor47 : Polynomial := [((163/1000),[]), ((-1),[0, 1]), ((1),[0, 4]), ((1),[1, 9]), ((-1),[3, 4]), ((1),[3, 8]), ((-1),[9])]

theorem factor47_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor47.eval phys := by
  unfold factor47
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 7 3 4 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor48 : Polynomial := [((1),[1, 3]), ((-1),[1, 5]), ((-1),[2, 3]), ((1),[2, 5])]

theorem factor48_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor48.eval phys := by
  unfold factor48
  have hc := S.contact_orders.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor49 : Polynomial := [((1),[0, 1]), ((-1),[0, 4]), ((-1),[1, 5]), ((1),[4, 5])]

theorem factor49_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor49.eval phys := by
  unfold factor49
  have hc := S.contact_orders.2.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor50 : Polynomial := [((-1),[2, 3]), ((1),[2, 5]), ((1),[3, 4]), ((-1),[4, 5])]

theorem factor50_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor50.eval phys := by
  unfold factor50
  have hc := S.central_quad_ceilings.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor51 : Polynomial := [((-406226/363329),[]), ((1000000/363329),[11])]

theorem factor51_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor51.eval phys := by
  unfold factor51
  have hb : (203113/500000) ≤ physical a h b c e f X 11 := by
    have h := (hbox 11).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor52 : Polynomial := [((451079/331216),[]), ((-62500/20701),[13])]

theorem factor52_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor52.eval phys := by
  unfold factor52
  have hb : physical a h b c e f X 13 ≤ (451079/1000000) := by
    have h := (hbox 13).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor53 : Polynomial := [((-119863/331216),[]), ((62500/20701),[13])]

theorem factor53_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor53.eval phys := by
  unfold factor53
  have hb : (119863/1000000) ≤ physical a h b c e f X 13 := by
    have h := (hbox 13).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor54 : Polynomial := [((-62709458532891/250000000000000),[]), ((-201767/1000000),[2]), ((62917/1000000),[2, 3]), ((2777/20000),[2, 5]), ((93/1000),[2, 11]), ((-93/1000),[2, 13]), ((125419/500000),[3, 4]), ((279/1000),[3, 10]), ((-279/1000),[3, 12]), ((-90521/200000),[4, 5]), ((907/1000),[4, 11]), ((-907/1000),[4, 13]), ((62751/200000),[5]), ((119618166313/250000000000),[5, 10]), ((-119618166313/250000000000),[5, 12]), ((-907/1000),[10]), ((60631833687/250000000000),[10, 13]), ((-279/1000),[11]), ((-60631833687/250000000000),[11, 12]), ((907/1000),[12]), ((279/1000),[13])]

theorem factor54_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor54.eval phys := by
  unfold factor54
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(119618166313/250000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(78919/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(294767/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(155917/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor55 : Polynomial := [((8042639450937/250000000000000),[]), ((93/500),[0]), ((92397/1000000),[0, 2]), ((-278397/1000000),[0, 4]), ((-721/1000),[0, 10]), ((-4938/15625),[2]), ((44727/200000),[2, 3]), ((82953031773/200000000000),[2, 5]), ((-82953031773/200000000000),[2, 11]), ((-7527/200000),[3, 4]), ((-347/500),[3, 10]), ((844250376029/1000000000000),[4, 5]), ((-844250376029/1000000000000),[4, 11]), ((-347/500),[5]), ((77992232553/500000000000),[5, 10]), ((844250376029/1000000000000),[10]), ((347/500),[11])]

theorem factor55_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor55.eval phys := by
  unfold factor55
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(26127/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(185397/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor56 : Polynomial := [((40762423/200000000),[]), ((308729/1000000),[0]), ((294767/1000000),[0, 2]), ((-294767/1000000),[0, 4]), ((505271/1000000),[0, 10]), ((-407/500),[0, 12]), ((397611/1000000),[2]), ((187759/1000000),[2, 3]), ((-787137/1000000),[2, 11]), ((-93/1000),[2, 13]), ((-187759/1000000),[3, 4]), ((909729/1000000),[3, 10]), ((-601/1000),[3, 12]), ((787137/1000000),[4, 11]), ((93/1000),[4, 13]), ((-787137/1000000),[10]), ((-283/200),[10, 13]), ((-909729/1000000),[11]), ((283/200),[11, 12]), ((-93/1000),[12]), ((601/1000),[13])]

theorem factor56_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor56.eval phys := by
  unfold factor56
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(215729/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(294767/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(187759/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor57 : Polynomial := [((-36712837321311/200000000000000),[]), ((93/1000),[1]), ((93/1000),[1, 5]), ((-279/1000),[1, 11]), ((-45814508373/200000000000),[2]), ((93/1000),[2, 3]), ((24591/500000),[2, 5]), ((35978108373/200000000000),[2, 11]), ((93/1000),[3, 4]), ((-279/1000),[3, 10]), ((1252063/1000000),[4, 5]), ((-296227108373/200000000000),[4, 11]), ((-93/1000),[5]), ((-260249/200000),[5, 10]), ((296227108373/200000000000),[10]), ((279/1000),[11])]

theorem factor57_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor57.eval phys := by
  unfold factor57
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),false,(558063/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),false,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(121449/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),true,(157427108373/200000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor58 : Polynomial := [((273659256527771/250000000000000),[]), ((279/1000),[0]), ((-93/1000),[0, 2]), ((-907/1000),[0, 4]), ((375743/1000000),[2]), ((-468743/1000000),[2, 3]), ((93/1000),[2, 5]), ((93/1000),[2, 13]), ((-213428727153/250000000000),[3, 4]), ((279/1000),[3, 12]), ((307364477153/250000000000),[4, 5]), ((907/1000),[4, 13]), ((-330614477153/250000000000),[5]), ((721/1000),[5, 12]), ((-907/1000),[12]), ((-279/1000),[13])]

theorem factor58_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor58.eval phys := by
  unfold factor58
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(205697/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),false,(110580227153/250000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),false,(880137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor59 : Polynomial := [((49555407564424739/500000000000000000),[]), ((-144263/1000000),[1]), ((-2796966449/10000000000),[1, 3]), ((93/1000),[1, 5]), ((4550776449/10000000000),[1, 9]), ((-62059/500000),[1, 13]), ((-144263/1000000),[3, 4]), ((4550776449/10000000000),[3, 8]), ((-62059/500000),[3, 12]), ((-298857/1000000),[4, 5]), ((235798508373/200000000000),[4, 9]), ((-176027108373/200000000000),[4, 13]), ((-93/1000),[5]), ((628021539847/500000000000),[5, 8]), ((-478593039847/500000000000),[5, 12]), ((-235798508373/200000000000),[8]), ((-77050537829/1000000000000),[8, 13]), ((-4550776449/10000000000),[9]), ((77050537829/1000000000000),[9, 12]), ((176027108373/200000000000),[12]), ((62059/500000),[13])]

theorem factor59_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor59.eval phys := by
  unfold factor59
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(62059/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(391857/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(144263/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),false,(432093039847/500000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),true,(157427108373/200000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(4550776449/10000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor60 : Polynomial := [((-1764197271581319/100000000000000000),[]), ((-1257/100000),[1]), ((93/1000),[1, 5]), ((-93/1000),[1, 11]), ((1257/100000),[1, 13]), ((-205857/1000000),[4, 5]), ((134187/500000),[4, 9]), ((205857/1000000),[4, 11]), ((-17559/62500),[4, 13]), ((889403682067/1000000000000),[5, 8]), ((-337859682067/1000000000000),[5, 10]), ((-438687/1000000),[5, 12]), ((-134187/500000),[8]), ((-889403682067/1000000000000),[8, 11]), ((134187/500000),[8, 13]), ((889403682067/1000000000000),[9, 10]), ((-134187/500000),[9, 12]), ((-205857/1000000),[10]), ((-438687/1000000),[10, 13]), ((438687/1000000),[11, 12]), ((17559/62500),[12])]

theorem factor60_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor60.eval phys := by
  unfold factor60
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(438687/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(87687/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(205857/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),false,(889403682067/1000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(10557/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60],
  [(3657,[0, 1]), (10335,[0, 2]), (2488,[0, 3]), (1301,[4, 5]),
   (498,[6, 7]), (936,[8, 7]), (6051,[9, 10]), (6507,[9, 11]),
   (810,[9, 12]), (21042,[9, 13]), (5713,[9, 14]), (32,[15, 16]),
   (3798,[15, 17]), (1342,[15, 3]), (13137,[18]), (4330,[18, 5]),
   (17929,[18, 1]), (8136,[18, 17]), (184,[18, 19]), (2900,[18, 2]),
   (23,[18, 12]), (7680,[18, 20]), (5022,[18, 21]), (19241,[18, 13]),
   (52,[18, 14]), (3841,[22, 11]), (9764,[23, 10]), (4639,[23, 24]),
   (7680,[23, 3]), (15496,[23, 25]), (297,[26, 7]), (852,[27, 17]),
   (1313,[27, 3]), (55941,[28]), (1933,[28, 5]), (968,[28, 1]),
   (150,[28, 17]), (2778,[28, 2]), (23,[28, 12]), (6759,[28, 25]),
   (47,[28, 14]), (806,[29, 24]), (599,[30, 31]), (2334,[32, 16]),
   (4024,[32, 17]), (401,[32, 31]), (1764,[32, 20]), (81434,[33]),
   (1226,[33, 5]), (3674,[33, 17]), (390,[33, 11]), (12501,[33, 2]),
   (7035,[33, 3]), (40,[33, 34]), (8821,[33, 35]), (2006,[36, 2]),
   (51770,[37]), (297,[37, 16]), (13443,[37, 10]), (1383,[37, 17]),
   (357,[37, 19]), (354,[37, 31]), (1136,[37, 3]), (813,[37, 25]),
   (47,[37, 14]), (13964,[37, 35]), (51441,[38]), (18,[38, 5]),
   (8756,[38, 1]), (12044,[38, 24]), (14170,[38, 2]), (12303,[38, 20]),
   (59011,[38, 13]), (1094,[39, 3]), (5485,[40]), (72,[40, 16]),
   (8056,[40, 10]), (2848,[40, 24]), (3760,[40, 31]), (8999,[40, 20]),
   (51676,[40, 13]), (100000,[41]), (112,[41, 16]), (3018,[41, 10]),
   (8184,[41, 24]), (21978,[41, 2]), (2099,[41, 3]), (4987,[42, 1]),
   (275,[43, 7]), (8428,[44, 1]), (5022,[44, 34]), (227,[45, 16]),
   (2644,[45, 24]), (6844,[45, 35]), (26434,[45]), (2622,[45, 10]),
   (934,[45, 11]), (13824,[45, 2]), (23,[45, 46]), (5633,[47, 7]),
   (13,[48, 5]), (8213,[48, 1]), (21361,[48, 13]), (1551,[49, 1]),
   (7426,[50, 13]), (25,[16, 5, 13]), (280,[16, 1, 11]), (30,[16, 1, 14]),
   (50,[16, 24, 17]), (195,[16, 24, 11]), (20,[16, 17, 2]), (89,[5, 17, 34]),
   (225,[16, 17, 25]), (15,[16, 17, 51]), (166,[5, 24, 7]), (429,[16, 11, 2]),
   (56,[16, 11, 3]), (72,[5, 11, 13]), (374,[16, 2, 7]), (6,[16, 12, 3]),
   (129,[5, 3, 13]), (1,[16, 3, 52]), (1,[5, 34, 7]), (442,[16, 13, 7]),
   (218,[5, 25, 7]), (475,[1, 10, 11]), (1263,[1, 1, 34]), (107,[1, 24, 11]),
   (122,[1, 17, 34]), (42,[1, 24, 52]), (9,[1, 11, 11]), (326,[10, 11, 2]),
   (1,[1, 11, 46]), (13,[1, 11, 20]), (313,[1, 11, 34]), (180,[1, 11, 25]),
   (398,[1, 11, 14]), (234,[1, 19, 7]), (756,[1, 2, 34]), (156,[1, 12, 3]),
   (22,[1, 12, 7]), (118,[1, 3, 51]), (537,[1, 3, 53]), (911,[1, 34, 13]),
   (5,[1, 34, 14]), (338,[1, 34, 7]), (91,[1, 14, 7]), (24,[17, 17, 46]),
   (7,[17, 17, 34]), (109,[17, 17, 51]), (26,[24, 11, 2]), (11,[24, 11, 12]),
   (435,[24, 11, 3]), (22,[24, 11, 14]), (183,[24, 19, 7]), (266,[17, 46, 3]),
   (18,[17, 46, 13]), (72,[24, 46, 7]), (337,[17, 3, 51]), (417,[17, 3, 52]),
   (369,[24, 34, 7]), (210,[24, 51, 7]), (260,[17, 14, 7]), (15,[19, 11, 2]),
   (4,[11, 11, 3]), (34,[11, 31, 2]), (16,[11, 2, 46]), (410,[11, 2, 3]),
   (220,[11, 2, 25]), (346,[11, 2, 14]), (1127,[11, 2, 35]), (473,[11, 2, 7]),
   (26,[11, 46, 13]), (108,[11, 20, 3]), (465,[11, 3, 13]), (47,[11, 3, 51]),
   (136,[11, 3, 7]), (110,[11, 34, 25]), (1226,[19, 13, 7]), (36,[31, 31, 14]),
   (78,[31, 31, 52]), (2,[31, 46, 14]), (45,[2, 46, 7]), (698,[31, 3, 34]),
   (218,[31, 3, 14]), (215,[2, 3, 51]), (483,[2, 34, 13]), (649,[2, 34, 7]),
   (1018,[2, 14, 7]), (190,[12, 3, 3]), (1,[46, 3, 51]), (5,[12, 3, 7]),
   (36,[46, 20, 7]), (141,[12, 13, 7]), (150,[3, 3, 52]), (133,[20, 34, 7]),
   (438,[3, 14, 7]), (1038,[34, 13, 7]), (2460,[54, 24]), (5436,[55, 17]),
   (6205,[56, 24]), (1120,[57, 5]), (9391,[58, 1]), (20703,[59, 13]),
   (3189,[59, 31]), (255,[60, 16])]⟩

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage2.Weights
