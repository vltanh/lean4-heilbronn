module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmppStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.LowerPlacement

/-! The coordinate refinements following CS_FH/rmppmppmpmLHmpp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmppStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-105833/250000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(105833/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-279/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2]), ((-1),[0, 2]), ((1),[0, 4]), ((-720177/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(720177/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-374417/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(374417/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-305411/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(305411/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2]), ((-1),[1]), ((-68591/200000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(68591/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-313943/1000000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(313943/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-347/500),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(153/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-347/500),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[2, 7]), ((-1),[1, 7]), ((-26153/250000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,6),true,(26153/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[6, 13]), ((-1),[3, 6]), ((-1),[13]), ((-1),[7, 12]), ((1),[7]), ((1),[3, 12]), ((-70259/200000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,6,9),true,(70259/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6]), ((-280813/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,6),true,(280813/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[5, 6]), ((1),[0, 6]), ((168187/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),false,(168187/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-214129/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(214129/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-119411/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(119411/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-79799/250000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(79799/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[8, 11]), ((-1),[1, 11]), ((-1),[9, 10]), ((1),[1, 9]), ((-159871/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(159871/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[8, 11]), ((-1),[2, 11]), ((-1),[9, 10]), ((1),[2, 9]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8]), ((-197057/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(197057/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[1, 7]), ((-1),[5, 6]), ((1),[1, 5]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-170041/500000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(170041/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[6, 11]), ((-1),[0, 6]), ((-1),[7, 10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor29 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-93/125),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor30 : Polynomial := [((1),[2, 13]), ((-1),[13]), ((1),[3, 12]), ((-1),[1, 3]), ((-449/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hc := S.domain.quad_checked hs (q := (1,2,9,3)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor31 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor32 : Polynomial := [((1),[2, 5]), ((-13857/20000),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have ht0 := S.domain.triangle_checked hs (t := (0, 1, 2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,pointAt,cloud,Bracket.eval,sgArea,sarea] at ht0
  have h0 : (93/1000) ≤ a*(c-b) := by linarith only [ht0]
  have ht1 := S.domain.triangle_checked hs (t := (0, 1, 5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,pointAt,cloud,Bracket.eval,sgArea,sarea] at ht1
  have h1 : (279/1000) ≤ b*(h-a) := by linarith only [ht1]
  have hc := S.lower_ear_cost h0 h1 (by norm_num) (k := (6417/20000))
    (by norm_num) (by norm_num)
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hc ⊢
  linarith only [hc]

def factor33 : Polynomial := [((-12085573/12500000),[5]), ((12085573/12500000),[0]), ((627264/390625),[5, 8]), ((-627264/390625),[0, 8])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 5) (b := 0)
        (c := 1) (d := 7) (e := 3) (by decide +kernel)
      have he0 := exported_hold S hbox hs (⟨areaIndex (0,1,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((2641/5000) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := exported_hold S hbox hs (⟨areaIndex (0,1,7),true,(188519/1000000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((4341/10000) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := exported_hold S hbox hs (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((3049/10000) : ℝ)^2 ≤ sarea (W 1) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (2641/5000)) (v := (4341/10000))
        (w := (3049/10000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  have hb := exported_hold S hbox hs (⟨areaIndex (3,5,7),false,(12779/20000)⟩ : Endpoint)
    (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  have hp : 0 ≤ sgArea true (Bracket.eval W (0,3,5)) := by
    rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)]
    exact (S.domain.area_vars (areaIndex (0,3,5))).1
  have hm := mul_le_mul_of_nonneg_right hb hp
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc hm ⊢
  nlinarith only [hc,hm]

def factor34 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((1),[1, 7]), ((-1),[0, 1]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-93/1000),[])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]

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
   factor36_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,1,true,(143463/1000000)⟩, ⟨1,0,false,(153349/500000)⟩,
   ⟨1,1,true,(79249/250000)⟩, ⟨1,5,true,(162633/200000)⟩,
   ⟨2,2,true,(324389/500000)⟩, ⟨3,13,false,(532583/1000000)⟩,
   ⟨4,13,true,(164723/1000000)⟩, ⟨5,2,true,(326861/500000)⟩]

def state0 : Box := [((119863/1000000),(153349/500000)), ((79249/250000),(201211/500000)), ((326861/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((162633/200000),(1)), ((21133/200000),(597551/1000000)), ((14411/100000),(341761/500000)), ((125567/250000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(285871/500000)), ((38947/62500),(437703/500000)), ((186837/250000),(1)), ((164723/1000000),(532583/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,2,true,(659951/1000000)⟩, ⟨7,3,true,(624373/1000000)⟩,
   ⟨7,12,true,(787171/1000000)⟩, ⟨7,13,false,(8947/20000)⟩,
   ⟨8,2,false,(87471/100000)⟩, ⟨8,12,true,(206061/250000)⟩,
   ⟨9,4,true,(585283/1000000)⟩, ⟨10,4,true,(652479/1000000)⟩]

def state1 : Box := [((119863/1000000),(153349/500000)), ((79249/250000),(201211/500000)), ((659951/1000000),(87471/100000)), ((624373/1000000),(907/1000)), ((652479/1000000),(881577/1000000)), ((162633/200000),(1)), ((21133/200000),(597551/1000000)), ((14411/100000),(341761/500000)), ((125567/250000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(285871/500000)), ((38947/62500),(437703/500000)), ((206061/250000),(1)), ((164723/1000000),(8947/20000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨11,7,true,(46893/250000)⟩, ⟨12,6,false,(263367/500000)⟩,
   ⟨13,7,false,(340733/500000)⟩, ⟨14,6,false,(332079/1000000)⟩,
   ⟨15,7,false,(793/1250)⟩, ⟨16,9,true,(214107/1000000)⟩,
   ⟨17,11,true,(664143/1000000)⟩, ⟨18,8,true,(505181/1000000)⟩]

def state2 : Box := [((119863/1000000),(153349/500000)), ((79249/250000),(201211/500000)), ((659951/1000000),(87471/100000)), ((624373/1000000),(907/1000)), ((652479/1000000),(881577/1000000)), ((162633/200000),(1)), ((21133/200000),(332079/1000000)), ((46893/250000),(793/1250)), ((505181/1000000),(788577/1000000)), ((214107/1000000),(117717/200000)), ((679461/2000000),(285871/500000)), ((664143/1000000),(437703/500000)), ((206061/250000),(1)), ((164723/1000000),(8947/20000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,8,true,(516191/1000000)⟩, ⟨20,9,true,(47417/200000)⟩,
   ⟨21,8,true,(119613/200000)⟩, ⟨21,9,false,(490077/1000000)⟩,
   ⟨22,8,false,(196269/250000)⟩, ⟨23,9,true,(59923/250000)⟩,
   ⟨24,7,false,(517021/1000000)⟩, ⟨25,6,false,(233939/1000000)⟩]

def state3 : Box := [((119863/1000000),(153349/500000)), ((79249/250000),(201211/500000)), ((659951/1000000),(87471/100000)), ((624373/1000000),(907/1000)), ((652479/1000000),(881577/1000000)), ((162633/200000),(1)), ((21133/200000),(233939/1000000)), ((46893/250000),(517021/1000000)), ((119613/200000),(196269/250000)), ((59923/250000),(490077/1000000)), ((679461/2000000),(285871/500000)), ((664143/1000000),(437703/500000)), ((206061/250000),(1)), ((164723/1000000),(8947/20000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨25,7,false,(506327/1000000)⟩, ⟨26,10,false,(3379/6250)⟩,
   ⟨27,7,false,(84913/200000)⟩, ⟨28,4,false,(87471/100000)⟩,
   ⟨29,11,true,(89031/125000)⟩, ⟨30,3,true,(343803/500000)⟩,
   ⟨30,12,true,(208697/250000)⟩, ⟨31,3,true,(793559/1000000)⟩]

def state4 : Box := [((119863/1000000),(153349/500000)), ((79249/250000),(201211/500000)), ((659951/1000000),(87471/100000)), ((793559/1000000),(907/1000)), ((652479/1000000),(87471/100000)), ((162633/200000),(1)), ((21133/200000),(233939/1000000)), ((46893/250000),(84913/200000)), ((119613/200000),(196269/250000)), ((59923/250000),(490077/1000000)), ((679461/2000000),(3379/6250)), ((89031/125000),(437703/500000)), ((208697/250000),(1)), ((164723/1000000),(8947/20000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨32,2,true,(13857/20000)⟩, ⟨33,8,true,(602097/1000000)⟩,
   ⟨34,0,true,(5211/31250)⟩, ⟨1,1,true,(167417/500000)⟩,
   ⟨1,5,true,(430027/500000)⟩, ⟨4,13,true,(172261/1000000)⟩,
   ⟨7,13,false,(27189/62500)⟩, ⟨8,2,false,(34937/40000)⟩]

def state5 : Box := [((5211/31250),(153349/500000)), ((167417/500000),(201211/500000)), ((13857/20000),(34937/40000)), ((793559/1000000),(907/1000)), ((652479/1000000),(87471/100000)), ((430027/500000),(1)), ((21133/200000),(233939/1000000)), ((46893/250000),(84913/200000)), ((602097/1000000),(196269/250000)), ((59923/250000),(490077/1000000)), ((679461/2000000),(3379/6250)), ((89031/125000),(437703/500000)), ((208697/250000),(1)), ((172261/1000000),(27189/62500))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨8,12,true,(21343/25000)⟩, ⟨10,4,true,(166201/250000)⟩,
   ⟨35,7,true,(60183/200000)⟩, ⟨36,6,true,(111611/1000000)⟩,
   ⟨20,9,true,(242481/1000000)⟩, ⟨21,8,true,(615197/1000000)⟩,
   ⟨21,9,false,(237061/500000)⟩, ⟨22,8,false,(156207/200000)⟩]

def state6 : Box := [((5211/31250),(153349/500000)), ((167417/500000),(201211/500000)), ((13857/20000),(34937/40000)), ((793559/1000000),(907/1000)), ((166201/250000),(87471/100000)), ((430027/500000),(1)), ((111611/1000000),(233939/1000000)), ((60183/200000),(84913/200000)), ((615197/1000000),(156207/200000)), ((242481/1000000),(237061/500000)), ((679461/2000000),(3379/6250)), ((89031/125000),(437703/500000)), ((21343/25000),(1)), ((172261/1000000),(27189/62500))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨23,9,true,(263141/1000000)⟩, ⟨24,6,true,(31711/250000)⟩,
   ⟨24,7,false,(16431/40000)⟩, ⟨25,6,false,(23541/125000)⟩,
   ⟨26,10,false,(133617/250000)⟩, ⟨27,0,true,(25071/125000)⟩,
   ⟨27,6,true,(158093/1000000)⟩, ⟨27,7,false,(348213/1000000)⟩]

def state7 : Box := [((25071/125000),(153349/500000)), ((167417/500000),(201211/500000)), ((13857/20000),(34937/40000)), ((793559/1000000),(907/1000)), ((166201/250000),(87471/100000)), ((430027/500000),(1)), ((158093/1000000),(23541/125000)), ((60183/200000),(348213/1000000)), ((615197/1000000),(156207/200000)), ((263141/1000000),(237061/500000)), ((679461/2000000),(133617/250000)), ((89031/125000),(437703/500000)), ((21343/25000),(1)), ((172261/1000000),(27189/62500))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨27,11,true,(156821/200000)⟩, ⟨28,4,false,(34937/40000)⟩,
   ⟨30,12,true,(106739/125000)⟩, ⟨31,3,true,(20371/25000)⟩,
   ⟨1,1,true,(348997/1000000)⟩, ⟨1,5,true,(89387/100000)⟩,
   ⟨4,13,true,(22167/125000)⟩, ⟨7,13,false,(84951/200000)⟩]

def state8 : Box := [((25071/125000),(153349/500000)), ((348997/1000000),(201211/500000)), ((13857/20000),(34937/40000)), ((20371/25000),(907/1000)), ((166201/250000),(34937/40000)), ((89387/100000),(1)), ((158093/1000000),(23541/125000)), ((60183/200000),(348213/1000000)), ((615197/1000000),(156207/200000)), ((263141/1000000),(237061/500000)), ((679461/2000000),(133617/250000)), ((156821/200000),(437703/500000)), ((106739/125000),(1)), ((22167/125000),(84951/200000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨8,2,false,(174509/200000)⟩, ⟨8,12,true,(855439/1000000)⟩,
   ⟨10,4,true,(672801/1000000)⟩, ⟨35,0,false,(220131/1000000)⟩,
   ⟨35,1,true,(74811/200000)⟩, ⟨35,6,true,(83723/500000)⟩,
   ⟨35,7,true,(67561/200000)⟩, ⟨21,8,true,(658191/1000000)⟩]

def state9 : Box := [((25071/125000),(220131/1000000)), ((74811/200000),(201211/500000)), ((13857/20000),(174509/200000)), ((20371/25000),(907/1000)), ((672801/1000000),(34937/40000)), ((89387/100000),(1)), ((83723/500000),(23541/125000)), ((67561/200000),(348213/1000000)), ((658191/1000000),(156207/200000)), ((263141/1000000),(237061/500000)), ((679461/2000000),(133617/250000)), ((156821/200000),(437703/500000)), ((855439/1000000),(1)), ((22167/125000),(84951/200000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨21,9,false,(441143/1000000)⟩, ⟨22,8,false,(389967/500000)⟩,
   ⟨23,9,true,(34431/125000)⟩]

def state10 : Box := [((25071/125000),(220131/1000000)), ((74811/200000),(201211/500000)), ((13857/20000),(174509/200000)), ((20371/25000),(907/1000)), ((672801/1000000),(34937/40000)), ((89387/100000),(1)), ((83723/500000),(23541/125000)), ((67561/200000),(348213/1000000)), ((658191/1000000),(389967/500000)), ((34431/125000),(441143/1000000)), ((679461/2000000),(133617/250000)), ((156821/200000),(437703/500000)), ((855439/1000000),(1)), ((22167/125000),(84951/200000))]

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

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hb := refined S hbox hs
  have h0 := factor24_nonneg S hbox hs
  have h1 := IntervalCertificate.Polynomial.le_of_corners (p := factor24)
    (by decide +kernel) state10.lower state10.upper phys (-12650007921/500000000000) (fun i _ => hb i) (by decide +kernel)
  linarith only [h0,h1]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmppStage0.Coordinates
