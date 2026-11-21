module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following SE_HA/rmpmmmmmm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0]), ((271267/500000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),false,(271267/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-98281/250000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(98281/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-226249/500000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(226249/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-55077/125000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(55077/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1]), ((-636819/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(636819/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((74649/250000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(175351/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2]), ((74649/250000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(74649/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12]), ((-347/500),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12]), ((-279/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-813863/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),false,(186137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-66759/250000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(66759/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-77097/200000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(77097/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-359839/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(359839/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-288061/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(288061/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((197233/250000),[]), ((1),[3, 10])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(52767/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-1943/3125),[]), ((-1),[3, 10])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),false,(1182/3125)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8]), ((101519/250000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),false,(101519/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11]), ((-327617/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,8,9),true,(327617/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5]), ((-489699/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),true,(489699/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-63419/250000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(63419/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((-154783/500000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(154783/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12]), ((-288061/1000000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(288061/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor28 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((1),[5]), ((-1),[0]), ((-453203/1000000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(453203/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2]), ((-165287/500000),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(165287/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10]), ((-93/1000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor34.eval phys := by
  unfold factor34
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor35 : Polynomial := [((-1),[5, 12]), ((1),[4, 5]), ((-1),[8, 13]), ((1),[8]), ((1),[9, 12]), ((-1),[4, 9]), ((-449/1000),[])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor35.eval phys := by
  unfold factor35
  have hc := S.domain.quad_checked hs (q := (4,5,9,7)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor36 : Polynomial := [((-1),[10]), ((1),[8]), ((-68659/293379),[])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor36.eval phys := by
  unfold factor36
  obtain ⟨_,hah,_,_,hbc,_,_,_,_,_⟩ := S.anchors
  have hp := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hp
  rw [← signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)] at hp
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hp
  have hq := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(112977/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hq
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hq
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hq
  have hu := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),false,(880137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hu
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hu
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
  have hd : ((205977/1000000) : ℝ) ≤ (h-a)*(-((X 2).1-(X 1).1)) := by nlinarith only [hp,hq]
  have hm : h-a ≤ ((880137/1000000) : ℝ) := by linarith only [hu]
  have hx := distance_of_clearance (by norm_num : (0:ℝ) < (205977/1000000)) (sub_pos.mpr hah) hm hd
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hx ⊢
  linarith only [hx]

def factor37 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor37_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]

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
   factor32_nonneg S hbox hs,
   factor33_nonneg S hbox hs,
   factor34_nonneg S hbox hs,
   factor35_nonneg S hbox hs,
   factor36_nonneg S hbox hs,
   factor37_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,false,(267513/500000)⟩, ⟨1,13,false,(128469/250000)⟩,
   ⟨2,2,true,(60459/100000)⟩, ⟨3,3,true,(612553/1000000)⟩,
   ⟨3,13,false,(41431/100000)⟩, ⟨4,12,true,(371257/500000)⟩,
   ⟨5,12,true,(37969/50000)⟩, ⟨6,3,true,(613343/1000000)⟩]

def state0 : Box := [((119863/1000000),(267513/500000)), ((21139/200000),(72009/250000)), ((60459/100000),(881577/1000000)), ((613343/1000000),(907/1000)), ((21139/200000),(72009/250000)), ((607827/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((513747/1000000),(881851/1000000)), ((43717/200000),(683183/1000000)), ((9071/31250),(645551/1000000)), ((44249/125000),(378051/500000)), ((37969/50000),(1)), ((119863/1000000),(41431/100000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,4,false,(267221/1000000)⟩, ⟨7,5,true,(613343/1000000)⟩,
   ⟨8,3,true,(377441/500000)⟩, ⟨8,13,false,(117689/500000)⟩,
   ⟨9,5,false,(117527/125000)⟩, ⟨10,5,true,(389949/500000)⟩,
   ⟨11,9,true,(34417/100000)⟩, ⟨12,0,false,(100617/200000)⟩]

def state1 : Box := [((119863/1000000),(100617/200000)), ((21139/200000),(72009/250000)), ((60459/100000),(881577/1000000)), ((377441/500000),(907/1000)), ((21139/200000),(267221/1000000)), ((389949/500000),(117527/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((513747/1000000),(881851/1000000)), ((34417/100000),(683183/1000000)), ((9071/31250),(645551/1000000)), ((44249/125000),(378051/500000)), ((37969/50000),(1)), ((119863/1000000),(117689/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,8,true,(536367/1000000)⟩, ⟨14,8,false,(434121/500000)⟩,
   ⟨15,10,false,(15851/25000)⟩, ⟨16,11,false,(744793/1000000)⟩,
   ⟨17,11,true,(2889/8000)⟩, ⟨18,9,true,(176051/500000)⟩,
   ⟨19,11,true,(15643/40000)⟩, ⟨20,8,true,(549731/1000000)⟩]

def state2 : Box := [((119863/1000000),(100617/200000)), ((21139/200000),(72009/250000)), ((60459/100000),(881577/1000000)), ((377441/500000),(907/1000)), ((21139/200000),(267221/1000000)), ((389949/500000),(117527/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((549731/1000000),(434121/500000)), ((176051/500000),(683183/1000000)), ((9071/31250),(15851/25000)), ((15643/40000),(744793/1000000)), ((37969/50000),(1)), ((119863/1000000),(117689/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨21,10,true,(145887/500000)⟩, ⟨22,11,true,(79629/200000)⟩,
   ⟨23,8,true,(138851/250000)⟩, ⟨23,9,false,(669381/1000000)⟩,
   ⟨24,8,true,(116041/200000)⟩, ⟨25,10,true,(5094/15625)⟩,
   ⟨26,9,true,(381597/1000000)⟩, ⟨27,1,false,(267221/1000000)⟩]

def state3 : Box := [((119863/1000000),(100617/200000)), ((21139/200000),(267221/1000000)), ((60459/100000),(881577/1000000)), ((377441/500000),(907/1000)), ((21139/200000),(267221/1000000)), ((389949/500000),(117527/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((116041/200000),(434121/500000)), ((381597/1000000),(669381/1000000)), ((5094/15625),(15851/25000)), ((79629/200000),(744793/1000000)), ((37969/50000),(1)), ((119863/1000000),(117689/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨28,1,true,(22673/200000)⟩, ⟨29,0,false,(487013/1000000)⟩,
   ⟨30,4,true,(22673/200000)⟩, ⟨31,13,true,(6053/50000)⟩,
   ⟨2,2,true,(30613/50000)⟩, ⟨5,12,true,(191637/250000)⟩,
   ⟨32,2,false,(420301/500000)⟩, ⟨32,12,true,(165081/200000)⟩]

def state4 : Box := [((119863/1000000),(487013/1000000)), ((22673/200000),(267221/1000000)), ((30613/50000),(420301/500000)), ((377441/500000),(907/1000)), ((22673/200000),(267221/1000000)), ((389949/500000),(117527/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((116041/200000),(434121/500000)), ((381597/1000000),(669381/1000000)), ((5094/15625),(15851/25000)), ((79629/200000),(744793/1000000)), ((165081/200000),(1)), ((6053/50000),(117689/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨6,4,false,(53287/200000)⟩, ⟨8,3,true,(394293/500000)⟩,
   ⟨8,13,false,(547/2500)⟩, ⟨9,5,false,(469451/500000)⟩,
   ⟨10,5,true,(156007/200000)⟩, ⟨14,8,false,(857973/1000000)⟩,
   ⟨15,10,false,(633483/1000000)⟩, ⟨16,11,false,(18491/25000)⟩]

def state5 : Box := [((119863/1000000),(487013/1000000)), ((22673/200000),(267221/1000000)), ((30613/50000),(420301/500000)), ((394293/500000),(907/1000)), ((22673/200000),(53287/200000)), ((156007/200000),(469451/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((116041/200000),(857973/1000000)), ((381597/1000000),(669381/1000000)), ((5094/15625),(633483/1000000)), ((79629/200000),(18491/25000)), ((165081/200000),(1)), ((6053/50000),(547/2500))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨33,11,false,(364047/500000)⟩, ⟨19,11,true,(398541/1000000)⟩,
   ⟨22,11,true,(430877/1000000)⟩, ⟨23,8,true,(588929/1000000)⟩,
   ⟨23,9,false,(32841/50000)⟩, ⟨24,8,true,(594141/1000000)⟩,
   ⟨25,10,true,(342017/1000000)⟩, ⟨26,9,true,(437783/1000000)⟩]

def state6 : Box := [((119863/1000000),(487013/1000000)), ((22673/200000),(267221/1000000)), ((30613/50000),(420301/500000)), ((394293/500000),(907/1000)), ((22673/200000),(53287/200000)), ((156007/200000),(469451/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((594141/1000000),(857973/1000000)), ((437783/1000000),(32841/50000)), ((342017/1000000),(633483/1000000)), ((430877/1000000),(364047/500000)), ((165081/200000),(1)), ((6053/50000),(547/2500))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨34,5,true,(394293/500000)⟩, ⟨27,1,false,(53287/200000)⟩,
   ⟨35,8,true,(7433/12500)⟩, ⟨36,10,false,(124789/200000)⟩,
   ⟨37,0,true,(127881/1000000)⟩, ⟨28,1,true,(11467/100000)⟩,
   ⟨29,0,false,(485699/1000000)⟩, ⟨30,4,true,(11467/100000)⟩]

def state7 : Box := [((127881/1000000),(485699/1000000)), ((11467/100000),(53287/200000)), ((30613/50000),(420301/500000)), ((394293/500000),(907/1000)), ((11467/100000),(53287/200000)), ((394293/500000),(469451/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((7433/12500),(857973/1000000)), ((437783/1000000),(32841/50000)), ((342017/1000000),(124789/200000)), ((430877/1000000),(364047/500000)), ((165081/200000),(1)), ((6053/50000),(547/2500))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨31,13,true,(128111/1000000)⟩, ⟨2,2,true,(122713/200000)⟩,
   ⟨32,2,false,(206201/250000)⟩, ⟨32,12,true,(41749/50000)⟩,
   ⟨6,4,false,(266301/1000000)⟩, ⟨8,3,true,(799029/1000000)⟩,
   ⟨8,13,false,(43653/200000)⟩, ⟨9,5,false,(468097/500000)⟩]

def state8 : Box := [((127881/1000000),(485699/1000000)), ((11467/100000),(53287/200000)), ((122713/200000),(206201/250000)), ((799029/1000000),(907/1000)), ((11467/100000),(266301/1000000)), ((394293/500000),(468097/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((7433/12500),(857973/1000000)), ((437783/1000000),(32841/50000)), ((342017/1000000),(124789/200000)), ((430877/1000000),(364047/500000)), ((41749/50000),(1)), ((128111/1000000),(43653/200000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨14,8,false,(213107/250000)⟩, ⟨33,11,false,(357501/500000)⟩,
   ⟨22,11,true,(18017/40000)⟩, ⟨23,8,true,(644529/1000000)⟩,
   ⟨23,9,false,(650771/1000000)⟩, ⟨25,10,true,(174927/500000)⟩,
   ⟨26,9,true,(57027/125000)⟩, ⟨34,5,true,(799029/1000000)⟩]

def state9 : Box := [((127881/1000000),(485699/1000000)), ((11467/100000),(53287/200000)), ((122713/200000),(206201/250000)), ((799029/1000000),(907/1000)), ((11467/100000),(266301/1000000)), ((799029/1000000),(468097/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((644529/1000000),(213107/250000)), ((57027/125000),(650771/1000000)), ((174927/500000),(124789/200000)), ((18017/40000),(357501/500000)), ((41749/50000),(1)), ((128111/1000000),(43653/200000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨27,1,false,(266301/1000000)⟩, ⟨36,10,false,(773/1250)⟩]

def state10 : Box := [((127881/1000000),(485699/1000000)), ((11467/100000),(266301/1000000)), ((122713/200000),(206201/250000)), ((799029/1000000),(907/1000)), ((11467/100000),(266301/1000000)), ((799029/1000000),(468097/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((644529/1000000),(213107/250000)), ((57027/125000),(650771/1000000)), ((174927/500000),(773/1250)), ((18017/40000),(357501/500000)), ((41749/50000),(1)), ((128111/1000000),(43653/200000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state10.Holds phys := by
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
  exact refineBox_sound h9 hf cuts10_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage0.Coordinates
