module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following SE_HA/rmpmmmpmmpLLp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4]), ((93891/250000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),false,(93891/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-246139/500000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(246139/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-140301/500000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(140301/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-422549/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(422549/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2, 5]), ((-1),[1, 5]), ((-484607/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(484607/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-101547/250000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(101547/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[6, 13]), ((-1),[3, 6]), ((-1),[13]), ((-1),[7, 12]), ((1),[7]), ((1),[3, 12]), ((-208927/500000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,6,9),true,(208927/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-47301/500000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(47301/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((769839/1000000),[]), ((1),[3, 10])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(230161/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-323991/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(323991/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3]), ((-347/500),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,6),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8]), ((425563/1000000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),false,(425563/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-88323/250000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(88323/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[4, 7]), ((-1),[0, 4]), ((-1),[6]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[6, 11]), ((-1),[5, 6]), ((-1),[7, 10]), ((1),[5, 10]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((907/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((792023/1000000),[]), ((1),[3, 6])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,6),true,(207977/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-347/500),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-73561/250000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(73561/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-347/500),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]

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
   factor28_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,1,false,(195709/500000)⟩, ⟨1,2,true,(559319/1000000)⟩,
   ⟨2,4,true,(9963/31250)⟩, ⟨3,2,true,(57157/100000)⟩,
   ⟨4,2,true,(295151/500000)⟩, ⟨5,13,false,(226403/500000)⟩,
   ⟨6,13,false,(439777/1000000)⟩, ⟨7,6,true,(21497/200000)⟩]

def state0 : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(195709/500000)), ((295151/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((9963/31250),(78551/200000)), ((226711/250000),(1)), ((21497/200000),(7257/40000)), ((593439/1000000),(190803/250000)), ((788513/1000000),(881851/1000000)), ((32887/100000),(683183/1000000)), ((21777/62500),(150429/250000)), ((382269/1000000),(13719/20000)), ((788513/1000000),(1)), ((119863/1000000),(439777/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨8,11,false,(658073/1000000)⟩, ⟨9,10,true,(184057/500000)⟩,
   ⟨10,3,true,(31191/40000)⟩, ⟨11,9,true,(14769/40000)⟩,
   ⟨12,10,true,(389431/1000000)⟩, ⟨13,11,true,(469853/1000000)⟩,
   ⟨14,10,false,(558903/1000000)⟩, ⟨15,7,true,(298759/500000)⟩]

def state1 : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(195709/500000)), ((295151/500000),(881577/1000000)), ((31191/40000),(907/1000)), ((9963/31250),(78551/200000)), ((226711/250000),(1)), ((21497/200000),(7257/40000)), ((298759/500000),(190803/250000)), ((788513/1000000),(881851/1000000)), ((14769/40000),(683183/1000000)), ((389431/1000000),(558903/1000000)), ((469853/1000000),(658073/1000000)), ((788513/1000000),(1)), ((119863/1000000),(439777/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨16,6,true,(118027/1000000)⟩, ⟨17,7,false,(190349/250000)⟩,
   ⟨0,1,false,(15637/40000)⟩, ⟨18,5,false,(989287/1000000)⟩,
   ⟨6,13,false,(433229/1000000)⟩, ⟨19,7,false,(379799/500000)⟩,
   ⟨20,7,false,(757447/1000000)⟩, ⟨21,7,false,(751347/1000000)⟩]

def state2 : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(15637/40000)), ((295151/500000),(881577/1000000)), ((31191/40000),(907/1000)), ((9963/31250),(78551/200000)), ((226711/250000),(989287/1000000)), ((118027/1000000),(7257/40000)), ((298759/500000),(751347/1000000)), ((788513/1000000),(881851/1000000)), ((14769/40000),(683183/1000000)), ((389431/1000000),(558903/1000000)), ((469853/1000000),(658073/1000000)), ((788513/1000000),(1)), ((119863/1000000),(433229/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨22,0,false,(101153/500000)⟩, ⟨22,8,true,(798229/1000000)⟩,
   ⟨23,8,false,(434121/500000)⟩, ⟨24,13,false,(425083/1000000)⟩,
   ⟨8,11,false,(163119/250000)⟩, ⟨10,3,true,(792381/1000000)⟩,
   ⟨11,9,true,(381899/1000000)⟩, ⟨12,10,true,(196551/500000)⟩]

def state3 : Box := [((119863/1000000),(101153/500000)), ((21139/200000),(15637/40000)), ((295151/500000),(881577/1000000)), ((792381/1000000),(907/1000)), ((9963/31250),(78551/200000)), ((226711/250000),(989287/1000000)), ((118027/1000000),(7257/40000)), ((298759/500000),(751347/1000000)), ((798229/1000000),(434121/500000)), ((381899/1000000),(683183/1000000)), ((196551/500000),(558903/1000000)), ((469853/1000000),(163119/250000)), ((788513/1000000),(1)), ((119863/1000000),(425083/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨13,11,true,(477231/1000000)⟩, ⟨25,9,false,(669381/1000000)⟩,
   ⟨14,10,false,(17353/31250)⟩, ⟨15,6,false,(17613/100000)⟩,
   ⟨15,7,true,(310571/500000)⟩, ⟨16,6,true,(29857/250000)⟩,
   ⟨17,7,false,(749371/1000000)⟩, ⟨0,1,false,(389957/1000000)⟩]

def state4 : Box := [((119863/1000000),(101153/500000)), ((21139/200000),(389957/1000000)), ((295151/500000),(881577/1000000)), ((792381/1000000),(907/1000)), ((9963/31250),(78551/200000)), ((226711/250000),(989287/1000000)), ((29857/250000),(17613/100000)), ((310571/500000),(749371/1000000)), ((798229/1000000),(434121/500000)), ((381899/1000000),(669381/1000000)), ((196551/500000),(17353/31250)), ((477231/1000000),(163119/250000)), ((788513/1000000),(1)), ((119863/1000000),(425083/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨26,1,true,(106967/1000000)⟩, ⟨27,12,true,(798229/1000000)⟩,
   ⟨2,4,true,(40343/125000)⟩, ⟨28,13,true,(6003/50000)⟩,
   ⟨4,2,true,(596821/1000000)⟩, ⟨18,5,false,(490567/500000)⟩,
   ⟨21,7,false,(742727/1000000)⟩, ⟨22,0,false,(90909/500000)⟩]

def state5 : Box := [((119863/1000000),(90909/500000)), ((106967/1000000),(389957/1000000)), ((596821/1000000),(881577/1000000)), ((792381/1000000),(907/1000)), ((40343/125000),(78551/200000)), ((226711/250000),(490567/500000)), ((29857/250000),(17613/100000)), ((310571/500000),(742727/1000000)), ((798229/1000000),(434121/500000)), ((381899/1000000),(669381/1000000)), ((196551/500000),(17353/31250)), ((477231/1000000),(163119/250000)), ((798229/1000000),(1)), ((6003/50000),(425083/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨22,5,true,(919179/1000000)⟩, ⟨22,8,true,(161157/200000)⟩,
   ⟨23,8,false,(21661/25000)⟩, ⟨24,13,false,(52771/125000)⟩,
   ⟨8,11,false,(10164/15625)⟩, ⟨10,3,true,(795177/1000000)⟩,
   ⟨11,9,true,(15447/40000)⟩, ⟨12,10,true,(99033/250000)⟩]

def state6 : Box := [((119863/1000000),(90909/500000)), ((106967/1000000),(389957/1000000)), ((596821/1000000),(881577/1000000)), ((795177/1000000),(907/1000)), ((40343/125000),(78551/200000)), ((919179/1000000),(490567/500000)), ((29857/250000),(17613/100000)), ((310571/500000),(742727/1000000)), ((161157/200000),(21661/25000)), ((15447/40000),(669381/1000000)), ((99033/250000),(17353/31250)), ((477231/1000000),(10164/15625)), ((798229/1000000),(1)), ((6003/50000),(52771/125000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨13,11,true,(60047/125000)⟩, ⟨25,9,false,(166803/250000)⟩,
   ⟨14,10,false,(553759/1000000)⟩, ⟨15,6,false,(43071/250000)⟩,
   ⟨15,7,true,(624281/1000000)⟩, ⟨16,1,false,(92603/250000)⟩,
   ⟨16,6,true,(6039/50000)⟩, ⟨17,7,false,(185269/250000)⟩]

def state7 : Box := [((119863/1000000),(90909/500000)), ((106967/1000000),(92603/250000)), ((596821/1000000),(881577/1000000)), ((795177/1000000),(907/1000)), ((40343/125000),(78551/200000)), ((919179/1000000),(490567/500000)), ((6039/50000),(43071/250000)), ((624281/1000000),(185269/250000)), ((161157/200000),(21661/25000)), ((15447/40000),(166803/250000)), ((99033/250000),(553759/1000000)), ((60047/125000),(10164/15625)), ((798229/1000000),(1)), ((6003/50000),(52771/125000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state7.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  exact refineBox_sound h6 hf cuts7_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage1.Coordinates
