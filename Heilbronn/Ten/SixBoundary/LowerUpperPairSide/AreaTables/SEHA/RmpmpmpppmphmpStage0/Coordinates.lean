module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmpStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following SE_HA/rmpmpmpppmpHmp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmpStage0.Coordinates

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

def factor1 : Polynomial := [((1),[1, 3]), ((-1),[0, 1]), ((1),[0]), ((-96979/200000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(96979/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 3]), ((-1),[0, 2]), ((1),[0]), ((-717289/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(717289/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2]), ((-1),[0, 2]), ((1),[0, 4]), ((-713389/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(713389/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-480417/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(480417/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12]), ((-695199/1000000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(695199/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hb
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

def factor8 : Polynomial := [((293963/500000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(206037/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2]), ((-160573/500000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(160573/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((642919/1000000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(357081/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2]), ((642919/1000000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(642919/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[2, 7]), ((-1),[1, 7]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-294417/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(294417/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-296173/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(296173/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-94131/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(94131/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((888969/1000000),[]), ((1),[3, 8])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(111031/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-7653/50000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(7653/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-302307/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(302307/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-120157/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(120157/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-74957/500000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(74957/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-208321/500000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(208321/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-94133/500000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(94133/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-8619/50000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(8619/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8]), ((-443221/1000000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(443221/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10]), ((-38447/100000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),true,(38447/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8]), ((-93/1000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((-93/1000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((-93/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12]), ((-93/1000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((1),[2, 7]), ((-1),[0, 2]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6]), ((-405009/1000000),[])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,6),true,(405009/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6]), ((-347/500),[])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,6),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3]), ((-189067/500000),[])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(189067/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((1),[6, 13]), ((-1),[6]), ((-1),[4, 13]), ((-1),[7, 12]), ((1),[4, 7]), ((1),[12]), ((-185767/500000),[])]

theorem factor37_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,6,9),true,(185767/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12]), ((-290719/1000000),[])]

theorem factor38_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(290719/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((-1),[6, 11]), ((1),[3, 6]), ((1),[11]), ((1),[7, 10]), ((-1),[7]), ((-1),[3, 10]), ((-328993/1000000),[])]

theorem factor39_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,6,8),true,(328993/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-93/91),[])]

theorem factor40_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor40.eval phys := by
  unfold factor40
  have hc := S.domain.quad_checked hs (q := (0,2,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor41 : Polynomial := [((1),[2, 13]), ((-1),[4, 13]), ((1),[12]), ((-1),[1]), ((-93/125),[])]

theorem factor41_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor41.eval phys := by
  unfold factor41
  have hc := S.domain.quad_checked hs (q := (1,2,9,4)) (ps := [6, 7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor42 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-384251/1000000),[])]

theorem factor42_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(384251/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor43 : Polynomial := [((-1),[7]), ((1),[1, 7]), ((1),[3, 6]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor43_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor43.eval phys := by
  unfold factor43
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor44 : Polynomial := [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6]), ((-6657/15625),[])]

theorem factor44_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor44.eval phys := by
  unfold factor44
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,6),true,(6657/15625)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor45 : Polynomial := [((1),[6, 9]), ((-1),[1, 9]), ((-1),[7, 8]), ((1),[1, 7]), ((-93/1000),[])]

theorem factor45_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor45.eval phys := by
  unfold factor45
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor46 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-96291/500000),[])]

theorem factor46_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor46.eval phys := by
  unfold factor46
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(96291/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor47 : Polynomial := [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12]), ((-93/1000),[])]

theorem factor47_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor47.eval phys := by
  unfold factor47
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]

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
   factor47_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(7701/62500)⟩, ⟨1,0,true,(627/3125)⟩,
   ⟨2,1,true,(116343/1000000)⟩, ⟨3,3,true,(72631/100000)⟩,
   ⟨4,2,true,(11009/20000)⟩, ⟨5,0,false,(441917/1000000)⟩,
   ⟨5,2,true,(300501/500000)⟩, ⟨5,5,true,(758723/1000000)⟩]

def state0 : Box := [((627/3125),(441917/1000000)), ((116343/1000000),(201211/500000)), ((300501/500000),(860833/1000000)), ((72631/100000),(907/1000)), ((123409/250000),(199193/250000)), ((758723/1000000),(1)), ((330041/1000000),(132353/200000)), ((7701/62500),(137657/500000)), ((149259/250000),(881351/1000000)), ((188021/500000),(784871/1000000)), ((6629/62500),(610409/1000000)), ((378567/1000000),(852991/1000000)), ((838527/1000000),(1)), ((123177/1000000),(61693/125000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,13,false,(6432/15625)⟩, ⟨7,13,true,(124917/1000000)⟩,
   ⟨8,4,false,(76563/100000)⟩, ⟨9,2,false,(161689/200000)⟩,
   ⟨9,12,true,(877951/1000000)⟩, ⟨10,4,false,(131743/200000)⟩,
   ⟨11,4,false,(656249/1000000)⟩, ⟨12,7,true,(134373/1000000)⟩]

def state1 : Box := [((627/3125),(441917/1000000)), ((116343/1000000),(201211/500000)), ((300501/500000),(161689/200000)), ((72631/100000),(907/1000)), ((123409/250000),(656249/1000000)), ((758723/1000000),(1)), ((330041/1000000),(132353/200000)), ((134373/1000000),(137657/500000)), ((149259/250000),(881351/1000000)), ((188021/500000),(784871/1000000)), ((6629/62500),(610409/1000000)), ((378567/1000000),(852991/1000000)), ((877951/1000000),(1)), ((124917/1000000),(6432/15625))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,6,true,(73663/200000)⟩, ⟨14,6,false,(151703/250000)⟩,
   ⟨15,9,true,(106983/250000)⟩, ⟨16,8,false,(879641/1000000)⟩,
   ⟨17,9,false,(761739/1000000)⟩, ⟨18,8,false,(808727/1000000)⟩,
   ⟨19,11,true,(87359/200000)⟩, ⟨20,11,false,(102113/125000)⟩]

def state2 : Box := [((627/3125),(441917/1000000)), ((116343/1000000),(201211/500000)), ((300501/500000),(161689/200000)), ((72631/100000),(907/1000)), ((123409/250000),(656249/1000000)), ((758723/1000000),(1)), ((73663/200000),(151703/250000)), ((134373/1000000),(137657/500000)), ((149259/250000),(808727/1000000)), ((106983/250000),(761739/1000000)), ((6629/62500),(610409/1000000)), ((87359/200000),(102113/125000)), ((877951/1000000),(1)), ((124917/1000000),(6432/15625))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨21,10,true,(93771/500000)⟩, ⟨22,10,false,(52161/100000)⟩,
   ⟨23,9,false,(75621/100000)⟩, ⟨24,11,false,(810179/1000000)⟩,
   ⟨25,9,true,(137021/250000)⟩, ⟨26,11,true,(273377/500000)⟩,
   ⟨27,9,false,(725043/1000000)⟩, ⟨28,10,true,(64843/250000)⟩]

def state3 : Box := [((627/3125),(441917/1000000)), ((116343/1000000),(201211/500000)), ((300501/500000),(161689/200000)), ((72631/100000),(907/1000)), ((123409/250000),(656249/1000000)), ((758723/1000000),(1)), ((73663/200000),(151703/250000)), ((134373/1000000),(137657/500000)), ((149259/250000),(808727/1000000)), ((137021/250000),(725043/1000000)), ((64843/250000),(52161/100000)), ((273377/500000),(810179/1000000)), ((877951/1000000),(1)), ((124917/1000000),(6432/15625))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨29,8,true,(616157/1000000)⟩, ⟨30,10,false,(128767/250000)⟩,
   ⟨31,8,false,(381109/500000)⟩, ⟨32,11,false,(377199/500000)⟩,
   ⟨33,7,true,(150469/1000000)⟩, ⟨34,6,true,(383001/1000000)⟩,
   ⟨35,7,false,(270381/1000000)⟩, ⟨36,10,false,(10271/20000)⟩]

def state4 : Box := [((627/3125),(441917/1000000)), ((116343/1000000),(201211/500000)), ((300501/500000),(161689/200000)), ((72631/100000),(907/1000)), ((123409/250000),(656249/1000000)), ((758723/1000000),(1)), ((383001/1000000),(151703/250000)), ((150469/1000000),(270381/1000000)), ((616157/1000000),(381109/500000)), ((137021/250000),(725043/1000000)), ((64843/250000),(10271/20000)), ((273377/500000),(377199/500000)), ((877951/1000000),(1)), ((124917/1000000),(6432/15625))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨37,6,false,(593301/1000000)⟩, ⟨38,10,false,(20083/40000)⟩,
   ⟨39,10,false,(241547/500000)⟩, ⟨40,0,false,(68367/200000)⟩,
   ⟨40,12,true,(19111/20000)⟩, ⟨40,13,true,(270453/1000000)⟩,
   ⟨41,1,false,(385591/1000000)⟩, ⟨1,0,true,(21999/100000)⟩]

def state5 : Box := [((21999/100000),(68367/200000)), ((116343/1000000),(385591/1000000)), ((300501/500000),(161689/200000)), ((72631/100000),(907/1000)), ((123409/250000),(656249/1000000)), ((758723/1000000),(1)), ((383001/1000000),(593301/1000000)), ((150469/1000000),(270381/1000000)), ((616157/1000000),(381109/500000)), ((137021/250000),(725043/1000000)), ((64843/250000),(241547/500000)), ((273377/500000),(377199/500000)), ((19111/20000),(1)), ((270453/1000000),(6432/15625))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨1,1,true,(253129/1000000)⟩, ⟨3,2,true,(332163/500000)⟩,
   ⟨3,3,true,(129/160)⟩, ⟨4,2,true,(22797/31250)⟩,
   ⟨5,5,true,(407119/500000)⟩, ⟨6,13,false,(391799/1000000)⟩,
   ⟨42,1,false,(76959/200000)⟩, ⟨9,2,false,(798171/1000000)⟩]

def state6 : Box := [((21999/100000),(68367/200000)), ((253129/1000000),(76959/200000)), ((22797/31250),(798171/1000000)), ((129/160),(907/1000)), ((123409/250000),(656249/1000000)), ((407119/500000),(1)), ((383001/1000000),(593301/1000000)), ((150469/1000000),(270381/1000000)), ((616157/1000000),(381109/500000)), ((137021/250000),(725043/1000000)), ((64843/250000),(241547/500000)), ((273377/500000),(377199/500000)), ((19111/20000),(1)), ((270453/1000000),(391799/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨9,4,false,(600229/1000000)⟩, ⟨9,12,true,(958237/1000000)⟩,
   ⟨12,7,true,(170629/1000000)⟩, ⟨14,6,false,(28449/50000)⟩,
   ⟨19,11,true,(69331/125000)⟩, ⟨25,9,true,(113041/200000)⟩,
   ⟨26,11,true,(568529/1000000)⟩, ⟨27,9,false,(339807/500000)⟩]

def state7 : Box := [((21999/100000),(68367/200000)), ((253129/1000000),(76959/200000)), ((22797/31250),(798171/1000000)), ((129/160),(907/1000)), ((123409/250000),(600229/1000000)), ((407119/500000),(1)), ((383001/1000000),(28449/50000)), ((170629/1000000),(270381/1000000)), ((616157/1000000),(381109/500000)), ((113041/200000),(339807/500000)), ((64843/250000),(241547/500000)), ((568529/1000000),(377199/500000)), ((958237/1000000),(1)), ((270453/1000000),(391799/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨28,10,true,(155663/500000)⟩, ⟨29,8,true,(165551/250000)⟩,
   ⟨30,10,false,(227159/500000)⟩, ⟨31,8,false,(733111/1000000)⟩,
   ⟨31,9,false,(16827/25000)⟩, ⟨32,11,false,(179413/250000)⟩,
   ⟨43,1,false,(342811/1000000)⟩, ⟨43,6,true,(496169/1000000)⟩]

def state8 : Box := [((21999/100000),(68367/200000)), ((253129/1000000),(342811/1000000)), ((22797/31250),(798171/1000000)), ((129/160),(907/1000)), ((123409/250000),(600229/1000000)), ((407119/500000),(1)), ((496169/1000000),(28449/50000)), ((170629/1000000),(270381/1000000)), ((165551/250000),(733111/1000000)), ((113041/200000),(16827/25000)), ((155663/500000),(227159/500000)), ((568529/1000000),(179413/250000)), ((958237/1000000),(1)), ((270453/1000000),(391799/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨43,7,false,(5181/20000)⟩, ⟨33,7,true,(175891/1000000)⟩,
   ⟨44,7,false,(47471/200000)⟩, ⟨35,5,true,(102613/125000)⟩,
   ⟨37,6,false,(568883/1000000)⟩, ⟨38,10,false,(438171/1000000)⟩,
   ⟨45,6,true,(2491/5000)⟩, ⟨40,0,false,(31963/100000)⟩]

def state9 : Box := [((21999/100000),(31963/100000)), ((253129/1000000),(342811/1000000)), ((22797/31250),(798171/1000000)), ((129/160),(907/1000)), ((123409/250000),(600229/1000000)), ((102613/125000),(1)), ((2491/5000),(568883/1000000)), ((175891/1000000),(47471/200000)), ((165551/250000),(733111/1000000)), ((113041/200000),(16827/25000)), ((155663/500000),(438171/1000000)), ((568529/1000000),(179413/250000)), ((958237/1000000),(1)), ((270453/1000000),(391799/1000000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨40,12,true,(121207/125000)⟩, ⟨40,13,true,(292159/1000000)⟩,
   ⟨1,0,true,(264711/1000000)⟩, ⟨1,1,true,(70341/250000)⟩,
   ⟨3,3,true,(408921/500000)⟩, ⟨4,2,true,(754127/1000000)⟩,
   ⟨5,5,true,(54163/62500)⟩, ⟨6,13,false,(13837/40000)⟩]

def state10 : Box := [((264711/1000000),(31963/100000)), ((70341/250000),(342811/1000000)), ((754127/1000000),(798171/1000000)), ((408921/500000),(907/1000)), ((123409/250000),(600229/1000000)), ((54163/62500),(1)), ((2491/5000),(568883/1000000)), ((175891/1000000),(47471/200000)), ((165551/250000),(733111/1000000)), ((113041/200000),(16827/25000)), ((155663/500000),(438171/1000000)), ((568529/1000000),(179413/250000)), ((121207/125000),(1)), ((292159/1000000),(13837/40000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut :=
  [⟨9,2,false,(194203/250000)⟩, ⟨9,4,false,(33533/62500)⟩,
   ⟨9,12,true,(492581/500000)⟩, ⟨12,7,true,(46927/250000)⟩,
   ⟨14,6,false,(537999/1000000)⟩, ⟨15,1,false,(168393/500000)⟩,
   ⟨15,9,true,(149447/250000)⟩, ⟨19,11,true,(76271/125000)⟩]

def state11 : Box := [((264711/1000000),(31963/100000)), ((70341/250000),(168393/500000)), ((754127/1000000),(194203/250000)), ((408921/500000),(907/1000)), ((123409/250000),(33533/62500)), ((54163/62500),(1)), ((2491/5000),(537999/1000000)), ((46927/250000),(47471/200000)), ((165551/250000),(733111/1000000)), ((149447/250000),(16827/25000)), ((155663/500000),(438171/1000000)), ((76271/125000),(179413/250000)), ((492581/500000),(1)), ((292159/1000000),(13837/40000))]

theorem cuts11_checked : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut :=
  [⟨26,11,true,(61033/100000)⟩, ⟨27,3,true,(206477/250000)⟩,
   ⟨27,9,false,(328619/500000)⟩, ⟨28,10,true,(86901/250000)⟩,
   ⟨29,8,true,(337961/500000)⟩, ⟨46,10,false,(218789/500000)⟩,
   ⟨30,10,false,(96783/250000)⟩, ⟨31,4,true,(263817/500000)⟩]

def state12 : Box := [((264711/1000000),(31963/100000)), ((70341/250000),(168393/500000)), ((754127/1000000),(194203/250000)), ((206477/250000),(907/1000)), ((263817/500000),(33533/62500)), ((54163/62500),(1)), ((2491/5000),(537999/1000000)), ((46927/250000),(47471/200000)), ((337961/500000),(733111/1000000)), ((149447/250000),(328619/500000)), ((86901/250000),(96783/250000)), ((61033/100000),(179413/250000)), ((492581/500000),(1)), ((292159/1000000),(13837/40000))]

theorem cuts12_checked : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut :=
  [⟨31,8,false,(679347/1000000)⟩, ⟨31,9,false,(602621/1000000)⟩,
   ⟨31,12,true,(994431/1000000)⟩, ⟨31,13,true,(5154/15625)⟩,
   ⟨47,5,false,(447783/500000)⟩, ⟨47,13,false,(343287/1000000)⟩,
   ⟨32,5,true,(179033/200000)⟩, ⟨32,10,false,(174039/500000)⟩]

def state13 : Box := [((264711/1000000),(31963/100000)), ((70341/250000),(168393/500000)), ((754127/1000000),(194203/250000)), ((206477/250000),(907/1000)), ((263817/500000),(33533/62500)), ((179033/200000),(447783/500000)), ((2491/5000),(537999/1000000)), ((46927/250000),(47471/200000)), ((337961/500000),(679347/1000000)), ((149447/250000),(602621/1000000)), ((86901/250000),(174039/500000)), ((61033/100000),(179413/250000)), ((994431/1000000),(1)), ((5154/15625),(343287/1000000))]

theorem cuts13_checked : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut :=
  [⟨32,11,false,(19081/31250)⟩, ⟨32,12,true,(499541/500000)⟩,
   ⟨32,13,true,(171267/500000)⟩, ⟨43,1,false,(288141/1000000)⟩,
   ⟨43,3,true,(888007/1000000)⟩, ⟨43,6,true,(33289/62500)⟩,
   ⟨43,7,false,(194491/1000000)⟩]

def state14 : Box := [((264711/1000000),(31963/100000)), ((70341/250000),(288141/1000000)), ((754127/1000000),(194203/250000)), ((888007/1000000),(907/1000)), ((263817/500000),(33533/62500)), ((179033/200000),(447783/500000)), ((33289/62500),(537999/1000000)), ((46927/250000),(194491/1000000)), ((337961/500000),(679347/1000000)), ((149447/250000),(602621/1000000)), ((86901/250000),(174039/500000)), ((61033/100000),(19081/31250)), ((499541/500000),(1)), ((171267/500000),(343287/1000000))]

theorem cuts14_checked : refineBox factors state13 cuts14 = some state14 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state14.Holds phys := by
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
  have h10 := refineBox_sound h9 hf cuts10_checked
  have h11 := refineBox_sound h10 hf cuts11_checked
  have h12 := refineBox_sound h11 hf cuts12_checked
  have h13 := refineBox_sound h12 hf cuts13_checked
  exact refineBox_sound h13 hf cuts14_checked

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hb := refined S hbox hs
  have h0 := factor33_nonneg S hbox hs
  have h1 := IntervalCertificate.Polynomial.le_of_corners (p := factor33)
    (by decide +kernel) state14.lower state14.upper phys (-3540544651/1000000000000) (fun i _ => hb i) (by decide +kernel)
  linarith only [h0,h1]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmpStage0.Coordinates
