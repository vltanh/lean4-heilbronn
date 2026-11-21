module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadSpread
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for SE_HA/rmpmmmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmpStage1.Weights

open IntervalCertificate Cover SignTrace
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[0]), ((1),[3])]

theorem factor0_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor0.eval phys := by
  unfold factor0
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hae]

def factor1 : Polynomial := [((100/29),[]), ((-100/29),[12])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : physical a h b c e f X 12 ≤ (1) := by
    have h := (hbox 12).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((-1),[3]), ((1),[5])]

theorem factor2_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor3 : Polynomial := [((-105695/296727),[]), ((1000000/296727),[1])]

theorem factor3_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb : (21139/200000) ≤ physical a h b c e f X 1 := by
    have h := (hbox 1).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor4_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor5 : Polynomial := [((-119863/544157),[]), ((1000000/544157),[0])]

theorem factor5_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb : (119863/1000000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor6 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[0, 2])]

theorem factor6_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1000000/393939),[]), ((-1000000/393939),[5])]

theorem factor7_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  have hb : physical a h b c e f X 5 ≤ (1) := by
    have h := (hbox 5).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor8 : Polynomial := [((-19159/62500),[]), ((-1),[0, 1]), ((1),[0, 4]), ((1),[1])]

theorem factor8_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(19159/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-93/1000),[]), ((-1),[0, 1]), ((1),[1, 5])]

theorem factor9_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-3767/31250),[]), ((-1),[0, 1]), ((1),[0, 10]), ((1),[1, 11])]

theorem factor10_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(3767/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-93/1000),[]), ((-1),[0]), ((1),[0, 10]), ((-1),[3, 10]), ((1),[11])]

theorem factor11_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((402422/296727),[]), ((-1000000/296727),[1])]

theorem factor12_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor12.eval phys := by
  unfold factor12
  have hb : physical a h b c e f X 1 ≤ (201211/500000) := by
    have h := (hbox 1).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor13 : Polynomial := [((881577/404824),[]), ((-125000/50603),[2])]

theorem factor13_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor13.eval phys := by
  unfold factor13
  have hb : physical a h b c e f X 2 ≤ (881577/1000000) := by
    have h := (hbox 2).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor14 : Polynomial := [((-606061/300939),[]), ((1000000/300939),[3])]

theorem factor14_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor14.eval phys := by
  unfold factor14
  have hb : (606061/1000000) ≤ physical a h b c e f X 3 := by
    have h := (hbox 3).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor15 : Polynomial := [((-245178/634583),[]), ((1000000/634583),[4])]

theorem factor15_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor15.eval phys := by
  unfold factor15
  have hb : (122589/500000) ≤ physical a h b c e f X 4 := by
    have h := (hbox 4).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor16 : Polynomial := [((-606061/393939),[]), ((1000000/393939),[5])]

theorem factor16_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor16.eval phys := by
  unfold factor16
  have hb : (606061/1000000) ≤ physical a h b c e f X 5 := by
    have h := (hbox 5).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor17 : Polynomial := [((881851/470307),[]), ((-1000000/470307),[8])]

theorem factor17_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor17.eval phys := by
  unfold factor17
  have hb : physical a h b c e f X 8 ≤ (881851/1000000) := by
    have h := (hbox 8).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor18 : Polynomial := [((-194037/489146),[]), ((500000/244573),[9])]

theorem factor18_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor18.eval phys := by
  unfold factor18
  have hb : (194037/1000000) ≤ physical a h b c e f X 9 := by
    have h := (hbox 9).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor19 : Polynomial := [((634509/528844),[]), ((-250000/132211),[10])]

theorem factor19_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor19.eval phys := by
  unfold factor19
  have hb : physical a h b c e f X 10 ≤ (634509/1000000) := by
    have h := (hbox 10).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor20 : Polynomial := [((-264237/575956),[]), ((250000/143989),[11])]

theorem factor20_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor20.eval phys := by
  unfold factor20
  have hb : (264237/1000000) ≤ physical a h b c e f X 11 := by
    have h := (hbox 11).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor21 : Polynomial := [((-71/29),[]), ((100/29),[12])]

theorem factor21_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor21.eval phys := by
  unfold factor21
  have hb : (71/100) ≤ physical a h b c e f X 12 := by
    have h := (hbox 12).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor22 : Polynomial := [((-119863/432495),[]), ((200000/86499),[13])]

theorem factor22_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor22.eval phys := by
  unfold factor22
  have hb : (119863/1000000) ≤ physical a h b c e f X 13 := by
    have h := (hbox 13).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor23 : Polynomial := [((-93/1000),[]), ((1),[0, 4]), ((-1),[0, 10]), ((-1),[4, 11]), ((1),[10])]

theorem factor23_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((879761/634583),[]), ((-1000000/634583),[4])]

theorem factor24_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor24.eval phys := by
  unfold factor24
  have hb : physical a h b c e f X 4 ≤ (879761/1000000) := by
    have h := (hbox 4).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor25 : Polynomial := [((552358/432495),[]), ((-200000/86499),[13])]

theorem factor25_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor25.eval phys := by
  unfold factor25
  have hb : physical a h b c e f X 13 ≤ (276179/500000) := by
    have h := (hbox 13).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor26 : Polynomial := [((-93/1000),[]), ((-1),[1, 13]), ((1),[2, 13])]

theorem factor26_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((840193/575956),[]), ((-250000/143989),[11])]

theorem factor27_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor27.eval phys := by
  unfold factor27
  have hb : physical a h b c e f X 11 ≤ (840193/1000000) := by
    have h := (hbox 11).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor28 : Polynomial := [((-93/1000),[]), ((-1),[1, 3]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[9])]

theorem factor28_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((664020/544157),[]), ((-1000000/544157),[0])]

theorem factor29_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor29.eval phys := by
  unfold factor29
  have hb : physical a h b c e f X 0 ≤ (33201/50000) := by
    have h := (hbox 0).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor30 : Polynomial := [((-476753/404824),[]), ((125000/50603),[2])]

theorem factor30_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor30.eval phys := by
  unfold factor30
  have hb : (476753/1000000) ≤ physical a h b c e f X 2 := by
    have h := (hbox 2).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor31 : Polynomial := [((907000/300939),[]), ((-1000000/300939),[3])]

theorem factor31_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor31.eval phys := by
  unfold factor31
  have hb : physical a h b c e f X 3 ≤ (907/1000) := by
    have h := (hbox 3).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor32 : Polynomial := [((-105665/528844),[]), ((250000/132211),[10])]

theorem factor32_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor32.eval phys := by
  unfold factor32
  have hb : (21133/200000) ≤ physical a h b c e f X 10 := by
    have h := (hbox 10).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor33 : Polynomial := [((-93/1000),[]), ((1),[1]), ((-1),[1, 11]), ((1),[4, 11]), ((-1),[10])]

theorem factor33_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((-411544/470307),[]), ((1000000/470307),[8])]

theorem factor34_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor34.eval phys := by
  unfold factor34
  have hb : (51443/125000) ≤ physical a h b c e f X 8 := by
    have h := (hbox 8).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor35 : Polynomial := [((683183/489146),[]), ((-500000/244573),[9])]

theorem factor35_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor35.eval phys := by
  unfold factor35
  have hb : physical a h b c e f X 9 ≤ (683183/1000000) := by
    have h := (hbox 9).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor36 : Polynomial := [((907/1000),[]), ((-1),[2, 3]), ((1),[2, 5]), ((-1),[5])]

theorem factor36_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((-93/1000),[]), ((1),[2, 3]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[9])]

theorem factor37_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((-42699/125000),[]), ((1),[2]), ((-1),[2, 5]), ((1),[4, 5])]

theorem factor38_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(42699/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((-93/1000),[]), ((-1),[2]), ((1),[2, 9]), ((-1),[4, 9]), ((1),[8])]

theorem factor39_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((-93/1000),[]), ((-1),[2, 5]), ((1),[2, 11]), ((1),[5, 10])]

theorem factor40_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor40.eval phys := by
  unfold factor40
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor41 : Polynomial := [((-77503/500000),[]), ((1),[4, 5]), ((-1),[4, 9]), ((-1),[5, 8]), ((1),[8])]

theorem factor41_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(77503/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor42 : Polynomial := [((-9633/100000),[]), ((1),[4, 5]), ((-1),[4, 11]), ((-1),[5, 10]), ((1),[10])]

theorem factor42_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(9633/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor43 : Polynomial := [((-93/1000),[]), ((1),[4, 9]), ((-1),[4, 13]), ((-1),[8]), ((1),[8, 13]), ((-1),[9, 12]), ((1),[12])]

theorem factor43_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor43.eval phys := by
  unfold factor43
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor44 : Polynomial := [((-93/1000),[]), ((1),[5, 8]), ((-1),[5, 10]), ((-1),[8, 11]), ((1),[9, 10])]

theorem factor44_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor44.eval phys := by
  unfold factor44
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor45 : Polynomial := [((-93/1000),[]), ((1),[5, 8]), ((-1),[5, 12]), ((-1),[8, 13]), ((1),[9, 12])]

theorem factor45_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor45.eval phys := by
  unfold factor45
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor46 : Polynomial := [((-93/1000),[]), ((-1),[5, 10]), ((1),[5, 12]), ((1),[10, 13]), ((-1),[11, 12])]

theorem factor46_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor46.eval phys := by
  unfold factor46
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor47 : Polynomial := [((-93/1000),[]), ((1),[8, 11]), ((-1),[8, 13]), ((-1),[9, 10]), ((1),[9, 12]), ((1),[10, 13]), ((-1),[11, 12])]

theorem factor47_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor47.eval phys := by
  unfold factor47
  have hb := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor48 : Polynomial := [((-10137/20000),[]), ((1),[0, 4]), ((1),[0, 8]), ((-1),[0, 10]), ((-1),[0, 12]), ((-1),[4, 13]), ((-2),[8, 11]), ((1),[8, 13]), ((2),[9, 10]), ((-1),[9, 12]), ((-1),[10, 13]), ((1),[11, 12]), ((1),[12])]

theorem factor48_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor48.eval phys := by
  unfold factor48
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor49 : Polynomial := [((32/125),[]), ((1),[2, 3]), ((-1),[2, 5]), ((-1),[3, 4]), ((1),[4, 5])]

theorem factor49_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor49.eval phys := by
  unfold factor49
  have hc := S.domain.quad_checked hs (q := (2,3,4,5)) (ps := [7, 8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor50 : Polynomial := [((551/1000),[]), ((-1),[2]), ((1),[2, 13]), ((-1),[3, 4]), ((1),[3, 12]), ((-1),[13])]

theorem factor50_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor50.eval phys := by
  unfold factor50
  have hc := S.domain.quad_checked hs (q := (2,9,3,4)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor51 : Polynomial := [((-449/1000),[]), ((-1),[2, 5]), ((1),[2, 9]), ((1),[4, 5]), ((-1),[4, 9]), ((1),[8])]

theorem factor51_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor51.eval phys := by
  unfold factor51
  have hc := S.domain.quad_checked hs (q := (2,7,4,5)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor52 : Polynomial := [((-279/500),[]), ((-1),[2, 5]), ((-1),[2, 9]), ((1),[2, 11]), ((1),[2, 13]), ((1),[4, 5]), ((1),[4, 9]), ((-1),[4, 11]), ((-1),[4, 13]), ((-1),[8]), ((1),[10]), ((1),[12])]

theorem factor52_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor52.eval phys := by
  unfold factor52
  have hc := (quad_diagonal_of_signs S.domain hs 9 4 5 2 7 8 true false (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2 (by
      have hc := (S.contact_quad_caps hbox).2.1
      norm_num [Box.lower,Box.upper,box,max_def,pointAt,cloud,sarea] at hc ⊢
      linarith only [hc])
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor53 : Polynomial := [((-449/1000),[]), ((1),[4, 5]), ((-1),[4, 13]), ((-1),[5, 10]), ((1),[10, 13]), ((-1),[11, 12]), ((1),[12])]

theorem factor53_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor53.eval phys := by
  unfold factor53
  have hc := S.domain.quad_checked hs (q := (4,5,8,9)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor54 : Polynomial := [((1),[]), ((1),[2, 5]), ((-1),[2, 13]), ((-1),[4, 5]), ((1),[4, 13]), ((-1),[12])]

theorem factor54_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor54.eval phys := by
  unfold factor54
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor55 : Polynomial := [((1),[0, 1]), ((-1),[0, 2]), ((-1),[1, 3]), ((1),[2, 3])]

theorem factor55_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor55.eval phys := by
  unfold factor55
  have hc := S.contact_orders.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor56 : Polynomial := [((1),[1, 3]), ((-1),[1, 5]), ((-1),[2, 3]), ((1),[2, 5])]

theorem factor56_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor56.eval phys := by
  unfold factor56
  have hc := S.contact_orders.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor57 : Polynomial := [((-1),[2, 3]), ((1),[2, 5]), ((1),[3, 4]), ((-1),[4, 5])]

theorem factor57_nonneg (S : Setting a h b c e f X) (_hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor57.eval phys := by
  unfold factor57
  have hc := S.central_quad_ceilings.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor58 : Polynomial := [((-3787297331327/50000000000000),[]), ((-764167/1000000),[0, 1]), ((-35697/100000),[0, 4]), ((1121137/1000000),[0, 10]), ((93/1000),[0, 12]), ((-23189/100000),[1]), ((93/1000),[1, 5]), ((996057/1000000),[1, 11]), ((-93/1000),[1, 13]), ((3767/31250),[4, 5]), ((3127/25000),[4, 11]), ((-3767/31250),[4, 13]), ((-35969232139/50000000000),[5, 10]), ((20642032139/50000000000),[5, 12]), ((-3127/25000),[10]), ((35969232139/50000000000),[10, 13]), ((-35969232139/50000000000),[11, 12]), ((3767/31250),[12])]

theorem factor58_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor58.eval phys := by
  unfold factor58
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),false,(35969232139/50000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(32489/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,5,9),true,(44997/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(671167/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(3767/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor59 : Polynomial := [((355638333810983/2000000000000000),[]), ((-407643/1000000),[1, 3]), ((6143/20000),[1, 5]), ((55089/50000),[1, 9]), ((-694137/1000000),[1, 11]), ((-6143/20000),[1, 13]), ((-63804347881/100000000000),[3, 8]), ((104568647881/100000000000),[3, 10]), ((129453/1000000),[3, 12]), ((129453/1000000),[5]), ((-2199/12500),[5, 8]), ((-93/1000),[5, 10]), ((-167683/1000000),[5, 12]), ((173982347881/100000000000),[8, 11]), ((2199/12500),[8, 13]), ((63804347881/100000000000),[9]), ((-173982347881/100000000000),[9, 10]), ((-2199/12500),[9, 12]), ((93/1000),[10, 13]), ((-104568647881/100000000000),[11]), ((-93/1000),[11, 12]), ((-129453/1000000),[13])]

theorem factor59_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor59.eval phys := by
  unfold factor59
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),false,(314643/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),false,(6143/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,5,9),false,(95268647881/100000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(129453/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(2199/12500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor60 : Polynomial := [((773737651521/1000000000000),[]), ((108501/250000),[0]), ((-227113/500000),[0, 4]), ((10111/500000),[0, 10]), ((-121967/1000000),[0, 12]), ((-787137/1000000),[3, 4]), ((1221141/1000000),[3, 10]), ((-93/1000),[3, 12]), ((-93/1000),[4, 5]), ((1241363/1000000),[4, 11]), ((93/1000),[4, 13]), ((-93/1000),[5]), ((307967/1000000),[5, 10]), ((-1241363/1000000),[10]), ((-307967/1000000),[10, 13]), ((-1221141/1000000),[11]), ((307967/1000000),[11, 12]), ((-93/1000),[12]), ((93/1000),[13])]

theorem factor60_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor60.eval phys := by
  unfold factor60
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(307967/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),false,(880137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(121967/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(180613/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(85251/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor61 : Polynomial := [((-10356391/1000000000),[]), ((-157/250),[0, 1]), ((93/1000),[0, 2]), ((-8591/20000),[0, 4]), ((21151/20000),[0, 10]), ((-273087/1000000),[1]), ((93/1000),[1, 5]), ((901087/1000000),[1, 11]), ((3767/31250),[2]), ((-19159/62500),[2, 11]), ((3767/31250),[4, 5]), ((156463/1000000),[4, 11]), ((-19159/62500),[5, 10]), ((-156463/1000000),[10])]

theorem factor61_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor61.eval phys := by
  unfold factor61
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(19159/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(180087/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(6731/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(3767/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor62 : Polynomial := [((113073401967/500000000000),[]), ((671167/1000000),[0, 2]), ((164749/250000),[0, 4]), ((-330163/1000000),[0, 10]), ((-721/1000),[0, 12]), ((23189/100000),[2]), ((-23189/100000),[2, 5]), ((-671167/1000000),[2, 11]), ((-49989/125000),[4, 5]), ((-164749/250000),[4, 11]), ((315901/500000),[4, 13]), ((-279/1000),[5, 10]), ((315901/500000),[5, 12]), ((164749/250000),[10]), ((-721/1000),[10, 13]), ((721/1000),[11, 12]), ((-315901/500000),[12])]

theorem factor62_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor62.eval phys := by
  unfold factor62
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(13889/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),false,(671167/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),false,(269401/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),false,(164749/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor63 : Polynomial := [((-295512927/20000000000),[]), ((421833/1000000),[1, 3]), ((93/1000),[1, 5]), ((-111597/100000),[1, 9]), ((-93/1000),[1, 13]), ((-54297/100000),[2, 3]), ((93/1000),[2, 5]), ((1237107/1000000),[2, 9]), ((-93/1000),[2, 13]), ((121137/1000000),[3, 8]), ((3011/20000),[3, 12]), ((3011/20000),[5]), ((-6731/20000),[5, 8]), ((6731/20000),[8, 13]), ((-121137/1000000),[9]), ((-6731/20000),[9, 12]), ((-3011/20000),[13])]

theorem factor63_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor63.eval phys := by
  unfold factor63
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(6731/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (1,5,9),true,(44997/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(328833/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(3011/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor64 : Polynomial := [((-2278675555441/100000000000000),[]), ((1/1000000),[1, 3]), ((-71417/500000),[1, 5]), ((328833/1000000),[1, 11]), ((-93/1000),[1, 13]), ((-93/1000),[2, 3]), ((493079/1000000),[2, 5]), ((-261465873/200000000),[2, 11]), ((162850073/200000000),[2, 13]), ((328833/1000000),[3, 10]), ((-93/1000),[3, 12]), ((71417/500000),[5]), ((19391/1000000),[5, 10]), ((-51247/100000),[5, 12]), ((-265344073/200000000),[10, 13]), ((-328833/1000000),[11]), ((265344073/200000000),[11, 12]), ((93/1000),[13])]

theorem factor64_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor64.eval phys := by
  unfold factor64
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(317159/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(6731/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(71417/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),false,(198034073/200000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(328833/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(2199/12500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor65 : Polynomial := [((23/5000000000),[]), ((-235833/1000000),[1]), ((78383/250000),[1, 5]), ((-392167/1000000),[1, 11]), ((157/250),[1, 13]), ((29897/125000),[2]), ((-68899/1000000),[2, 5]), ((-390809/1000000),[2, 11]), ((-93/1000),[2, 13]), ((29897/125000),[4, 5]), ((-665383/1000000),[4, 11]), ((8591/20000),[4, 13]), ((-390809/1000000),[5, 10]), ((-93/1000),[5, 12]), ((665383/1000000),[10]), ((-21151/20000),[10, 13]), ((21151/20000),[11, 12]), ((-8591/20000),[12])]

theorem factor65_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor65.eval phys := by
  unfold factor65
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(328833/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(78383/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(6731/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,8,9),true,(29897/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(390809/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor66 : Polynomial := [((773737651521/1000000000000),[]), ((108501/250000),[0]), ((-227113/500000),[0, 4]), ((10111/500000),[0, 10]), ((-121967/1000000),[0, 12]), ((-787137/1000000),[3, 4]), ((1221141/1000000),[3, 10]), ((-93/1000),[3, 12]), ((-93/1000),[4, 5]), ((1241363/1000000),[4, 11]), ((93/1000),[4, 13]), ((-93/1000),[5]), ((307967/1000000),[5, 10]), ((-1241363/1000000),[10]), ((-307967/1000000),[10, 13]), ((-1221141/1000000),[11]), ((307967/1000000),[11, 12]), ((-93/1000),[12]), ((93/1000),[13])]

theorem factor66_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor66.eval phys := by
  unfold factor66
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(307967/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(121967/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),false,(880137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(180613/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(85251/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor67 : Polynomial := [((-295512927/20000000000),[]), ((421833/1000000),[1, 3]), ((93/1000),[1, 5]), ((-111597/100000),[1, 9]), ((-93/1000),[1, 13]), ((-54297/100000),[2, 3]), ((93/1000),[2, 5]), ((1237107/1000000),[2, 9]), ((-93/1000),[2, 13]), ((121137/1000000),[3, 8]), ((3011/20000),[3, 12]), ((3011/20000),[5]), ((-6731/20000),[5, 8]), ((6731/20000),[8, 13]), ((-121137/1000000),[9]), ((-6731/20000),[9, 12]), ((-3011/20000),[13])]

theorem factor67_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor67.eval phys := by
  unfold factor67
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(6731/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,5,9),true,(44997/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(328833/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(3011/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor68 : Polynomial := [((-13536100629/500000000000),[]), ((-1/1000000),[0]), ((93/1000),[0, 2]), ((-328833/1000000),[0, 10]), ((93/1000),[0, 12]), ((-93/1000),[2, 3]), ((447597/1000000),[2, 5]), ((-617367/500000),[2, 11]), ((787137/1000000),[2, 13]), ((328833/1000000),[3, 10]), ((-93/1000),[3, 12]), ((71417/500000),[5]), ((2829/125000),[5, 10]), ((-470229/1000000),[5, 12]), ((-628683/500000),[10, 13]), ((-328833/1000000),[11]), ((628683/500000),[11, 12]), ((93/1000),[13])]

theorem factor68_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor68.eval phys := by
  unfold factor68
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(328833/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(377229/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),false,(880137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(71417/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(354597/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor69 : Polynomial := [((18211342877/125000000000),[]), ((-93/500),[2, 3]), ((6143/20000),[2, 5]), ((880137/1000000),[2, 9]), ((-694137/1000000),[2, 11]), ((-6143/20000),[2, 13]), ((-141499/250000),[3, 8]), ((187999/250000),[3, 10]), ((7627/62500),[3, 12]), ((7627/62500),[5]), ((-20623/62500),[5, 8]), ((93/1000),[5, 10]), ((-96107/500000),[5, 12]), ((1446133/1000000),[8, 11]), ((20623/62500),[8, 13]), ((141499/250000),[9]), ((-1446133/1000000),[9, 10]), ((-20623/62500),[9, 12]), ((-93/1000),[10, 13]), ((-187999/250000),[11]), ((93/1000),[11, 12]), ((-7627/62500),[13])]

theorem factor69_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor69.eval phys := by
  unfold factor69
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),false,(6143/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),false,(164749/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(7627/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(20623/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor70 : Polynomial := [((-9195536512077/250000000000000),[]), ((93/1000),[0, 2]), ((93/1000),[0, 4]), ((-279/1000),[0, 8]), ((93/1000),[0, 12]), ((-10087/100000),[2]), ((-93/1000),[2, 3]), ((-278882236689/250000000000),[2, 9]), ((304099736689/250000000000),[2, 13]), ((-93/1000),[3, 4]), ((279/1000),[3, 8]), ((-93/1000),[3, 12]), ((-2829/125000),[4, 9]), ((-39119/500000),[4, 13]), ((2829/125000),[8]), ((-284540236689/250000000000),[8, 13]), ((-279/1000),[9]), ((284540236689/250000000000),[9, 12]), ((39119/500000),[12]), ((93/1000),[13])]

theorem factor70_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor70.eval phys := by
  unfold factor70
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),false,(455467/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(377229/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),false,(190232986689/250000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(354597/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor71 : Polynomial := [((3158148018979/12500000000000),[]), ((26879/125000),[1, 3]), ((-214591/500000),[1, 5]), ((-907/1000),[1, 9]), ((907/1000),[1, 11]), ((-292121/500000),[2, 3]), ((99799/125000),[2, 5]), ((198034073/200000000),[2, 9]), ((-198034073/200000000),[2, 11]), ((6731/20000),[3, 8]), ((-6731/20000),[3, 10]), ((-36921/100000),[5]), ((-6731/20000),[5, 8]), ((6731/20000),[5, 10]), ((16634073/200000000),[8, 11]), ((-6731/20000),[9]), ((-16634073/200000000),[9, 10]), ((6731/20000),[11])]

theorem factor71_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor71.eval phys := by
  unfold factor71
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(6731/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),false,(245621/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),false,(198034073/200000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(7627/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(6731/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),false,(6143/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor72 : Polynomial := [((18429925652008049/25000000000000000),[]), ((-615359/1000000),[0]), ((286813/500000),[0, 2]), ((118249/250000),[0, 4]), ((-279/1000),[0, 10]), ((-152263/1000000),[0, 12]), ((880137/1000000),[2]), ((-286813/500000),[2, 3]), ((-17111/15625),[2, 11]), ((214967/1000000),[2, 13]), ((-118249/250000),[3, 4]), ((279/1000),[3, 10]), ((152263/1000000),[3, 12]), ((-4554428973/50000000000),[4, 11]), ((48561278973/50000000000),[4, 13]), ((4554428973/50000000000),[10]), ((-59309628973/50000000000),[10, 13]), ((-279/1000),[11]), ((59309628973/50000000000),[11, 12]), ((-48561278973/50000000000),[12]), ((-152263/1000000),[13])]

theorem factor72_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor72.eval phys := by
  unfold factor72
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(152263/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),false,(286813/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),false,(43911278973/50000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),false,(118249/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(307967/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor73 : Polynomial := [((85239868993/200000000000),[]), ((13739/100000),[0]), ((3251/125000),[0, 4]), ((-41431/1000000),[0, 10]), ((-121967/1000000),[0, 12]), ((-94721/200000),[3, 4]), ((140799/200000),[3, 10]), ((-93/1000),[3, 12]), ((354597/1000000),[4, 11]), ((93/1000),[4, 13]), ((-354597/1000000),[10]), ((-307967/1000000),[10, 13]), ((-140799/200000),[11]), ((307967/1000000),[11, 12]), ((-93/1000),[12]), ((93/1000),[13])]

theorem factor73_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor73.eval phys := by
  unfold factor73
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),false,(94721/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(307967/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(354597/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(140799/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2]

def factor74 : Polynomial := [((30128604345617101/125000000000000000),[]), ((-82261/125000),[0]), ((-20623/62500),[0, 1]), ((174475273/200000000),[0, 2]), ((-42857673/200000000),[0, 10]), ((-269401/500000),[1, 3]), ((-5122778973/50000000000),[1, 5]), ((43911278973/50000000000),[1, 11]), ((235990245907/500000000000),[2, 3]), ((93/1000),[2, 5]), ((-672178428407/500000000000),[2, 11]), ((-565034245907/500000000000),[3, 10]), ((-269401/500000),[5]), ((43911278973/50000000000),[5, 10]), ((565034245907/500000000000),[11])]

theorem factor74_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor74.eval phys := by
  unfold factor74
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),false,(43911278973/50000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(58897/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(20623/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),false,(387941/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),false,(269401/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,5),false,(198034073/200000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor75 : Polynomial := [((-99544039/2000000000),[]), ((3011/20000),[0]), ((93/1000),[0, 1]), ((93/1000),[0, 2]), ((-6731/20000),[0, 8]), ((126499/500000),[1, 3]), ((-28049/31250),[1, 9]), ((-93/1000),[1, 13]), ((-12763/50000),[2, 3]), ((89983/100000),[2, 9]), ((-93/1000),[2, 13]), ((1131/500000),[3, 8]), ((3011/20000),[3, 12]), ((6731/20000),[8, 13]), ((-1131/500000),[9]), ((-6731/20000),[9, 12]), ((-3011/20000),[13])]

theorem factor75_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor75.eval phys := by
  unfold factor75
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(6731/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(142567/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (0,1,9),true,(112693/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),true,(110431/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(3011/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),false,(787137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factor76 : Polynomial := [((596887515713959/3125000000000000),[]), ((20801/1000000),[1, 3]), ((-93/1000),[1, 5]), ((578167/1000000),[1, 9]), ((-74871/125000),[1, 13]), ((-495497/1000000),[2, 3]), ((-4488710957/200000000000),[2, 5]), ((140788110957/200000000000),[2, 9]), ((-93/1000),[2, 13]), ((-220943/200000),[3, 8]), ((541957/500000),[3, 12]), ((-495497/1000000),[5]), ((140788110957/200000000000),[5, 8]), ((-93/1000),[5, 12]), ((841441/500000),[8, 13]), ((220943/200000),[9]), ((-841441/500000),[9, 12]), ((-541957/500000),[13])]

theorem factor76_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor76.eval phys := by
  unfold factor76
  have hl0 := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl0
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hl0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl0
  have hr0 := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(328833/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr0
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hr0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr0
  have hp0 := mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hr0)
  have hl1 := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl1
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hl1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl1
  have hr1 := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),false,(387941/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr1
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hr1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr1
  have hp1 := mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hr1)
  have hl2 := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),false,(495497/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl2
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hl2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl2
  have hr2 := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr2
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hr2
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr2
  have hp2 := mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hr2)
  have hl3 := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hl3
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hl3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hl3
  have hr3 := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(4813/15625)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hr3
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hr3
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hr3
  have hp3 := mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hr3)
  have hrel : 0 ≤ IntervalCertificate.Polynomial.eval [] phys := by
    norm_num [IntervalCertificate.Polynomial.eval,physical] <;> ring_nf <;> exact le_rfl
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hrel ⊢
  nlinarith only [hrel,hp0,hp1,hp2,hp3]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62, factor63, factor64, factor65, factor66, factor67, factor68, factor69, factor70, factor71, factor72, factor73, factor74, factor75, factor76]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60, .physical 61, .physical 62, .physical 63, .physical 64, .physical 65, .physical 66, .physical 67, .physical 68, .physical 69, .physical 70, .physical 71, .physical 72, .physical 73, .physical 74, .physical 75, .physical 76],
  [(52,[0, 1]), (75,[2, 3]), (2238,[4, 5]), (248,[6, 7]),
   (58,[8, 3]), (31,[9, 1]), (40,[10, 3]), (4891,[11]),
   (1098,[11, 5]), (237,[11, 12]), (252,[11, 13]), (278,[11, 14]),
   (2440,[11, 15]), (1237,[11, 16]), (18,[11, 17]), (834,[11, 18]),
   (2064,[11, 19]), (26,[11, 20]), (394,[11, 21]), (214,[11, 22]),
   (10000,[23]), (981,[23, 5]), (197,[23, 12]), (169,[23, 13]),
   (2920,[23, 14]), (222,[23, 24]), (1568,[23, 16]), (18,[23, 17]),
   (1349,[23, 18]), (1991,[23, 19]), (1878,[23, 20]), (2298,[23, 25]),
   (140,[26, 12]), (533,[26, 13]), (530,[26, 15]), (512,[26, 18]),
   (756,[26, 19]), (4124,[26, 27]), (5336,[28]), (2587,[28, 29]),
   (746,[28, 3]), (658,[28, 30]), (1368,[28, 31]), (449,[28, 24]),
   (327,[28, 16]), (776,[28, 32]), (5128,[28, 27]), (452,[28, 22]),
   (2559,[33]), (1375,[33, 29]), (579,[33, 13]), (2563,[33, 14]),
   (148,[33, 24]), (271,[33, 16]), (690,[33, 34]), (4355,[33, 35]),
   (2121,[33, 20]), (415,[33, 21]), (3637,[33, 22]), (196,[36, 31]),
   (3718,[37]), (1333,[37, 29]), (4,[37, 3]), (547,[37, 31]),
   (505,[37, 15]), (1370,[37, 16]), (797,[37, 32]), (6109,[37, 27]),
   (797,[37, 21]), (1330,[37, 22]), (387,[38, 1]), (2681,[39, 5]),
   (210,[39, 12]), (1025,[39, 14]), (3022,[39, 7]), (1487,[39, 32]),
   (580,[39, 20]), (118,[39, 25]), (1543,[40]), (385,[40, 12]),
   (1217,[40, 13]), (3137,[40, 14]), (1917,[40, 15]), (74,[40, 7]),
   (63,[40, 17]), (5165,[40, 35]), (620,[40, 19]), (210,[40, 20]),
   (160,[40, 21]), (2592,[40, 22]), (178,[41, 1]), (94,[42, 1]),
   (3937,[43]), (34,[43, 5]), (588,[43, 13]), (825,[43, 14]),
   (1966,[43, 7]), (70,[43, 32]), (6689,[43, 20]), (327,[43, 21]),
   (118,[43, 25]), (753,[44, 12]), (4331,[44, 22]), (780,[45, 29]),
   (209,[45, 12]), (913,[45, 30]), (815,[45, 24]), (666,[45, 32]),
   (263,[46]), (305,[46, 5]), (267,[46, 13]), (661,[46, 14]),
   (2068,[46, 15]), (388,[46, 7]), (530,[46, 34]), (5165,[46, 35]),
   (783,[46, 19]), (501,[46, 27]), (118,[46, 22]), (7151,[47]),
   (574,[47, 29]), (317,[47, 12]), (54,[47, 30]), (512,[47, 31]),
   (956,[47, 24]), (1166,[47, 16]), (1214,[47, 20]), (327,[47, 21]),
   (607,[48, 20]), (118,[48, 22]), (27,[49, 1]), (1559,[50, 5]),
   (59,[50, 24]), (304,[51, 1]), (1146,[52, 5]), (905,[52, 30]),
   (133,[52, 31]), (620,[52, 7]), (620,[52, 32]), (607,[52, 20]),
   (327,[53, 1]), (3091,[54, 5]), (204,[54, 3]), (1312,[54, 17]),
   (31,[55, 1]), (130,[56, 30]), (355,[56, 32]), (251,[56, 22]),
   (862,[57, 29]), (210,[57, 12]), (378,[57, 13]), (57,[57, 24]),
   (498,[57, 7]), (709,[57, 34]), (541,[57, 18]), (663,[57, 32]),
   (2074,[57, 22]), (147,[5, 5, 13]), (217,[5, 5, 24]), (155,[5, 29, 1]),
   (29,[5, 3, 27]), (21,[5, 12, 22]), (10,[5, 13, 13]), (75,[5, 13, 24]),
   (15,[5, 30, 17]), (45,[5, 13, 22]), (87,[5, 31, 17]), (12,[5, 31, 19]),
   (83,[5, 14, 1]), (7,[5, 24, 24]), (6,[5, 24, 17]), (182,[29, 7, 1]),
   (154,[5, 17, 22]), (12,[5, 35, 1]), (74,[29, 18, 1]), (162,[29, 19, 1]),
   (149,[5, 19, 22]), (299,[29, 27, 1]), (19,[29, 1, 22]), (67,[3, 12, 31]),
   (4,[12, 12, 7]), (108,[3, 3, 35]), (26,[3, 3, 25]), (1,[3, 13, 31]),
   (50,[12, 13, 7]), (34,[3, 13, 35]), (110,[12, 31, 31]), (4,[3, 31, 7]),
   (105,[12, 31, 17]), (170,[12, 31, 27]), (3,[3, 14, 1]), (2,[12, 24, 7]),
   (178,[3, 7, 17]), (27,[12, 7, 19]), (1,[3, 16, 1]), (18,[12, 7, 1]),
   (1,[12, 16, 22]), (107,[3, 17, 22]), (75,[3, 35, 1]), (93,[12, 27, 22]),
   (24,[13, 13, 22]), (21,[30, 31, 31]), (207,[30, 31, 7]), (8,[13, 31, 17]),
   (101,[30, 14, 1]), (120,[13, 31, 22]), (6,[13, 24, 7]), (49,[13, 7, 17]),
   (37,[13, 7, 32]), (32,[30, 7, 1]), (136,[13, 7, 22]), (58,[30, 35, 1]),
   (197,[13, 35, 22]), (20,[13, 27, 1]), (117,[31, 31, 34]), (39,[31, 31, 19]),
   (20,[14, 31, 1]), (22,[31, 15, 7]), (206,[31, 15, 22]), (30,[31, 7, 34]),
   (12,[31, 7, 19]), (26,[31, 7, 1]), (103,[14, 17, 1]), (10,[31, 34, 1]),
   (44,[14, 17, 22]), (117,[14, 35, 1]), (42,[14, 19, 1]), (26,[14, 27, 1]),
   (29,[15, 7, 7]), (3,[15, 7, 22]), (48,[7, 7, 19]), (22,[16, 7, 1]),
   (94,[7, 17, 1]), (30,[7, 18, 1]), (45,[7, 32, 1]), (342,[16, 27, 1]),
   (3,[7, 20, 1]), (11,[16, 1, 22]), (2,[7, 1, 25]), (49,[58, 16]),
   (118,[59, 7]), (530,[60, 19]), (1435,[61, 14]), (991,[62, 5]),
   (2318,[63, 29]), (524,[64, 5]), (80,[64, 20]), (101,[65, 3]),
   (2216,[66, 5]), (538,[67, 30]), (252,[68, 13]), (2325,[61, 20]),
   (664,[69, 7]), (215,[70, 13]), (12,[71, 31]), (698,[72, 7]),
   (2013,[73, 19]), (472,[61, 24]), (461,[74, 31]), (1511,[75, 31]),
   (341,[76, 7])]⟩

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
   factor76_nonneg S hbox hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmpStage1.Weights
