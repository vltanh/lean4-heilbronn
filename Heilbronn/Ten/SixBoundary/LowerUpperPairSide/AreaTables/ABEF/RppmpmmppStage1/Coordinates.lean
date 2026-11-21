module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmppStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_EF/rppmpmmpp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmppStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-121331/500000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(121331/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2]), ((-1),[0, 2]), ((1),[0, 4]), ((-501117/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(501117/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12]), ((-379443/500000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(379443/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-35017/100000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(35017/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((26979/100000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(73021/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1]), ((-48119/62500),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(48119/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((47851/200000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(152149/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((636619/1000000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(636619/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12]), ((-67149/500000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(67149/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12]), ((-385809/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(385809/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((636619/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(363381/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-21661/200000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(21661/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((317229/500000),[]), ((1),[3, 8])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(182771/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-44097/125000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(44097/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((878261/1000000),[]), ((1),[3, 10])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(121739/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3]), ((-278143/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(278143/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8]), ((-10391/40000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(10391/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((206373/500000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),false,(206373/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9]), ((-71597/250000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(71597/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-38941/125000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(38941/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-303057/1000000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(303057/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12]), ((-355431/1000000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(355431/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor28 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor29 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12]), ((-65449/250000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,9),true,(65449/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-34841/250000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(34841/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-2499/20000),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(2499/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8]), ((-20847/125000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(20847/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11]), ((-3459/15625),[])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(3459/15625)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]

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
   factor34_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(3759/31250)⟩, ⟨0,2,true,(214599/500000)⟩,
   ⟨1,1,true,(124407/1000000)⟩, ⟨2,2,true,(97679/200000)⟩,
   ⟨3,12,true,(215663/250000)⟩, ⟨4,5,true,(235229/500000)⟩,
   ⟨5,0,false,(15741/62500)⟩, ⟨5,4,false,(503447/1000000)⟩]

def state0 : Box := [((3759/31250),(15741/62500)), ((124407/1000000),(33267/62500)), ((97679/200000),(881577/1000000)), ((83449/200000),(907/1000)), ((54219/500000),(503447/1000000)), ((235229/500000),(243613/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68121/250000),(137171/200000)), ((147039/500000),(632887/1000000)), ((12217/31250),(907/1000)), ((537053/1000000),(907/1000)), ((215663/250000),(1)), ((3759/31250),(372181/500000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,4,true,(54439/500000)⟩, ⟨7,13,true,(4913/40000)⟩,
   ⟨8,12,true,(882751/1000000)⟩, ⟨9,4,false,(399661/1000000)⟩,
   ⟨10,2,false,(176281/200000)⟩, ⟨10,13,false,(36261/50000)⟩,
   ⟨11,3,false,(810677/1000000)⟩, ⟨12,13,false,(347791/500000)⟩]

def state1 : Box := [((3759/31250),(15741/62500)), ((124407/1000000),(33267/62500)), ((97679/200000),(176281/200000)), ((83449/200000),(810677/1000000)), ((54439/500000),(399661/1000000)), ((235229/500000),(243613/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68121/250000),(137171/200000)), ((147039/500000),(632887/1000000)), ((12217/31250),(907/1000)), ((537053/1000000),(907/1000)), ((882751/1000000),(1)), ((4913/40000),(347791/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,5,false,(470653/500000)⟩, ⟨14,5,false,(391331/500000)⟩,
   ⟨15,13,false,(41363/62500)⟩, ⟨16,9,false,(555037/1000000)⟩,
   ⟨17,1,true,(94897/500000)⟩, ⟨18,10,false,(13769/15625)⟩,
   ⟨19,11,false,(402839/500000)⟩, ⟨20,8,false,(600947/1000000)⟩]

def state2 : Box := [((3759/31250),(15741/62500)), ((94897/500000),(33267/62500)), ((97679/200000),(176281/200000)), ((83449/200000),(810677/1000000)), ((54439/500000),(399661/1000000)), ((235229/500000),(391331/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68121/250000),(600947/1000000)), ((147039/500000),(555037/1000000)), ((12217/31250),(13769/15625)), ((537053/1000000),(402839/500000)), ((882751/1000000),(1)), ((4913/40000),(41363/62500))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨21,8,true,(79201/250000)⟩, ⟨22,10,false,(847547/1000000)⟩,
   ⟨23,9,true,(307421/1000000)⟩, ⟨24,11,true,(547909/1000000)⟩,
   ⟨25,10,true,(213829/500000)⟩, ⟨26,9,false,(105803/200000)⟩,
   ⟨27,3,false,(391331/500000)⟩, ⟨28,1,false,(399661/1000000)⟩]

def state3 : Box := [((3759/31250),(15741/62500)), ((94897/500000),(399661/1000000)), ((97679/200000),(176281/200000)), ((83449/200000),(391331/500000)), ((54439/500000),(399661/1000000)), ((235229/500000),(391331/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79201/250000),(600947/1000000)), ((307421/1000000),(105803/200000)), ((213829/500000),(847547/1000000)), ((547909/1000000),(402839/500000)), ((882751/1000000),(1)), ((4913/40000),(41363/62500))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨28,4,true,(94897/500000)⟩, ⟨29,3,true,(229571/500000)⟩,
   ⟨0,0,true,(33617/250000)⟩, ⟨0,2,true,(139763/250000)⟩,
   ⟨30,13,true,(276727/1000000)⟩, ⟨1,1,true,(189809/1000000)⟩,
   ⟨31,13,false,(321649/500000)⟩, ⟨3,0,false,(58193/250000)⟩]

def state4 : Box := [((33617/250000),(58193/250000)), ((189809/1000000),(399661/1000000)), ((139763/250000),(176281/200000)), ((229571/500000),(391331/500000)), ((94897/500000),(399661/1000000)), ((235229/500000),(391331/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79201/250000),(600947/1000000)), ((307421/1000000),(105803/200000)), ((213829/500000),(847547/1000000)), ((547909/1000000),(402839/500000)), ((882751/1000000),(1)), ((276727/1000000),(321649/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨3,12,true,(45399/50000)⟩, ⟨4,5,true,(242319/500000)⟩,
   ⟨5,0,false,(112717/500000)⟩, ⟨32,13,false,(15711/25000)⟩,
   ⟨8,1,false,(149131/500000)⟩, ⟨8,4,false,(335393/1000000)⟩,
   ⟨8,12,true,(959703/1000000)⟩, ⟨9,4,false,(148751/500000)⟩]

def state5 : Box := [((33617/250000),(112717/500000)), ((189809/1000000),(149131/500000)), ((139763/250000),(176281/200000)), ((229571/500000),(391331/500000)), ((94897/500000),(148751/500000)), ((242319/500000),(391331/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79201/250000),(600947/1000000)), ((307421/1000000),(105803/200000)), ((213829/500000),(847547/1000000)), ((547909/1000000),(402839/500000)), ((959703/1000000),(1)), ((276727/1000000),(15711/25000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨10,2,false,(408091/500000)⟩, ⟨10,3,true,(121909/250000)⟩,
   ⟨10,13,false,(571753/1000000)⟩, ⟨11,3,false,(756493/1000000)⟩,
   ⟨13,5,false,(151421/200000)⟩, ⟨14,5,false,(699713/1000000)⟩,
   ⟨33,8,true,(10567/31250)⟩, ⟨33,9,true,(165191/500000)⟩]

def state6 : Box := [((33617/250000),(112717/500000)), ((189809/1000000),(149131/500000)), ((139763/250000),(408091/500000)), ((121909/250000),(756493/1000000)), ((94897/500000),(148751/500000)), ((242319/500000),(699713/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((10567/31250),(600947/1000000)), ((165191/500000),(105803/200000)), ((213829/500000),(847547/1000000)), ((547909/1000000),(402839/500000)), ((959703/1000000),(1)), ((276727/1000000),(571753/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨16,9,false,(252121/500000)⟩, ⟨17,0,true,(102381/500000)⟩,
   ⟨17,1,true,(278693/1000000)⟩, ⟨17,10,true,(797179/1000000)⟩,
   ⟨17,11,true,(95951/125000)⟩, ⟨34,2,false,(68759/100000)⟩,
   ⟨34,13,false,(562247/1000000)⟩, ⟨18,3,true,(717799/1000000)⟩]

def state7 : Box := [((102381/500000),(112717/500000)), ((278693/1000000),(149131/500000)), ((139763/250000),(68759/100000)), ((717799/1000000),(756493/1000000)), ((94897/500000),(148751/500000)), ((242319/500000),(699713/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((10567/31250),(600947/1000000)), ((165191/500000),(252121/500000)), ((797179/1000000),(847547/1000000)), ((95951/125000),(402839/500000)), ((959703/1000000),(1)), ((276727/1000000),(562247/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨18,10,false,(810287/1000000)⟩, ⟨18,13,false,(307733/1000000)⟩]

def state8 : Box := [((102381/500000),(112717/500000)), ((278693/1000000),(149131/500000)), ((139763/250000),(68759/100000)), ((717799/1000000),(756493/1000000)), ((94897/500000),(148751/500000)), ((242319/500000),(699713/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((10567/31250),(600947/1000000)), ((165191/500000),(252121/500000)), ((797179/1000000),(810287/1000000)), ((95951/125000),(402839/500000)), ((959703/1000000),(1)), ((276727/1000000),(307733/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state8.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  have h7 := refineBox_sound h6 hf cuts7_checked
  exact refineBox_sound h7 hf cuts8_checked

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hb := refined S hbox hs
  have h0 := factor19_nonneg S hbox hs
  have h1 := IntervalCertificate.Polynomial.le_of_corners (p := factor19)
    (by decide +kernel) state8.lower state8.upper phys (-80158932023/1000000000000) (fun i _ => hb i) (by decide +kernel)
  linarith only [h0,h1]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmppStage1.Coordinates
