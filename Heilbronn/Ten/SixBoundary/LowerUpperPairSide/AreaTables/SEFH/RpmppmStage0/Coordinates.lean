module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AxisDirections

/-! The coordinate refinements following SE_FH/rpmppm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-73573/250000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(73573/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[5]), ((-1),[0]), ((-382889/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(382889/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-73573/250000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(73573/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-35159/50000),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(14841/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-35159/50000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(35159/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12]), ((-23781/62500),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(23781/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12]), ((-347/500),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((68577/100000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(31423/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-49853/500000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(49853/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-286087/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(286087/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-12323/62500),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(12323/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-314547/1000000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(314547/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-108349/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(108349/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12]), ((-2149/12500),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(2149/12500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-83059/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(83059/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-296459/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(296459/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor21 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((68577/100000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(68577/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((-880137/1000000),[10]), ((880137/1000000),[8]), ((171577/1000000),[11]), ((-171577/1000000),[9]), ((-193087/1000000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hcross := crossing_of_signs hs (u := 3) (v := 5) (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
  have harea0 := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea0
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at harea0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea0
  have harea1 := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(100087/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea1
  rw [← signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)] at harea1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea1
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  obtain ⟨hj,hk,_⟩ := S.right_location
  obtain ⟨hx,hx1,hy,hy1⟩ := S.free_open 3
  have hSide := (S.side_gaps (by have hh := (hbox 1).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) (by have hh := (hbox 2).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).2.2.2
  have hprojx : projectedGap (hull a h b c e f X) 3 5 .x false (93/907) := by
    norm_num [projectedGap,Axis.coordinate,hull,hullLabel,cloud,max_def,min_def]
    split_ifs <;> linarith only [ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc,hj,hk,hx,hx1,hy,hy1,hSide]
  have hdirx := S.axis_gap hcross .x (by norm_num) hprojx
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdirx
  have hsignx : ((X 2).1-(X 1).1) ≤ 0 := by linarith only [hdirx,mul_nonneg (by norm_num : (0:ℝ) ≤ (93/907)) (abs_nonneg ((X 2).2-(X 1).2))]
  have hboundx00 : (119863/1000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hlowerx : (-880137/1000000) ≤ ((X 3).2-1) := by linarith only [hboundx00]
  have htx := mul_le_mul_of_nonpos_right hlowerx hsignx
  have hprojy : projectedGap (hull a h b c e f X) 3 5 .y true (0) := S.projection_order (by decide +kernel)
  have hdiry := S.axis_gap hcross .y (by norm_num) hprojy
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdiry
  have hsigny : 0 ≤ ((X 2).2-(X 1).2) := by linarith only [hdiry]
  have hboundy10 : f ≤ (881577/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hboundy11 : (71/100) ≤ (X 3).1 := (by have hh := (hbox 12).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have huppery : (f-(X 3).1) ≤ (171577/1000000) := by linarith only [hboundy10, hboundy11]
  have hty := mul_le_mul_of_nonneg_right huppery hsigny
  norm_num [IntervalCertificate.Polynomial.eval,physical] at htx hty ⊢
  nlinarith only [harea0,harea1,htx,hty]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]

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
   factor27_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,false,(10409/15625)⟩, ⟨0,5,true,(453687/1000000)⟩,
   ⟨1,0,false,(617111/1000000)⟩, ⟨1,5,true,(15711/31250)⟩,
   ⟨2,4,true,(33437/100000)⟩, ⟨3,4,true,(452701/1000000)⟩,
   ⟨4,4,true,(32921/62500)⟩, ⟨5,13,false,(276737/500000)⟩]

def state0 : Box := [((119863/1000000),(617111/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((32921/62500),(881577/1000000)), ((15711/31250),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(276737/500000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,13,false,(279571/1000000)⟩, ⟨7,3,false,(850209/1000000)⟩,
   ⟨8,9,true,(64253/500000)⟩, ⟨9,9,false,(163169/200000)⟩,
   ⟨10,8,true,(224019/1000000)⟩, ⟨11,10,false,(147967/250000)⟩,
   ⟨12,11,false,(223627/250000)⟩, ⟨13,10,true,(3847/31250)⟩]

def state1 : Box := [((119863/1000000),(617111/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(850209/1000000)), ((32921/62500),(881577/1000000)), ((15711/31250),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224019/1000000),(907/1000)), ((64253/500000),(163169/200000)), ((3847/31250),(147967/250000)), ((277727/1000000),(223627/250000)), ((71/100),(1)), ((119863/1000000),(279571/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨14,11,true,(42571/100000)⟩, ⟨15,9,true,(215863/1000000)⟩,
   ⟨16,9,true,(55839/200000)⟩, ⟨17,8,false,(788577/1000000)⟩,
   ⟨18,11,true,(108877/200000)⟩, ⟨19,10,false,(292559/500000)⟩,
   ⟨20,2,true,(32921/62500)⟩, ⟨21,1,false,(562461/1000000)⟩]

def state2 : Box := [((119863/1000000),(617111/1000000)), ((21139/200000),(562461/1000000)), ((32921/62500),(881577/1000000)), ((83193/200000),(850209/1000000)), ((32921/62500),(881577/1000000)), ((15711/31250),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224019/1000000),(788577/1000000)), ((55839/200000),(163169/200000)), ((3847/31250),(292559/500000)), ((108877/200000),(223627/250000)), ((71/100),(1)), ((119863/1000000),(279571/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨22,1,false,(21957/40000)⟩, ⟨23,2,false,(109083/125000)⟩,
   ⟨4,4,true,(535551/1000000)⟩, ⟨7,3,false,(84449/100000)⟩,
   ⟨9,9,false,(350369/500000)⟩, ⟨15,9,true,(285981/1000000)⟩,
   ⟨17,8,false,(78591/100000)⟩, ⟨18,11,true,(544971/1000000)⟩]

def state3 : Box := [((119863/1000000),(617111/1000000)), ((21139/200000),(21957/40000)), ((32921/62500),(109083/125000)), ((83193/200000),(84449/100000)), ((535551/1000000),(881577/1000000)), ((15711/31250),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224019/1000000),(78591/100000)), ((285981/1000000),(350369/500000)), ((3847/31250),(292559/500000)), ((544971/1000000),(223627/250000)), ((71/100),(1)), ((119863/1000000),(279571/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨19,10,false,(292089/500000)⟩, ⟨20,2,true,(535551/1000000)⟩,
   ⟨20,4,false,(109083/125000)⟩, ⟨24,0,true,(15157/125000)⟩,
   ⟨25,1,true,(13229/125000)⟩, ⟨1,5,true,(100829/200000)⟩,
   ⟨22,1,false,(135003/250000)⟩, ⟨22,13,true,(60639/500000)⟩]

def state4 : Box := [((15157/125000),(617111/1000000)), ((13229/125000),(135003/250000)), ((535551/1000000),(109083/125000)), ((83193/200000),(84449/100000)), ((535551/1000000),(109083/125000)), ((100829/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224019/1000000),(78591/100000)), ((285981/1000000),(350369/500000)), ((3847/31250),(292089/500000)), ((544971/1000000),(223627/250000)), ((71/100),(1)), ((60639/500000),(279571/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨23,2,false,(54463/62500)⟩, ⟨23,12,true,(89047/125000)⟩,
   ⟨26,3,false,(421641/500000)⟩, ⟨4,4,true,(268859/500000)⟩,
   ⟨6,13,false,(8659/31250)⟩, ⟨7,3,false,(168383/200000)⟩,
   ⟨9,9,false,(696831/1000000)⟩, ⟨10,8,true,(112187/500000)⟩]

def state5 : Box := [((15157/125000),(617111/1000000)), ((13229/125000),(135003/250000)), ((535551/1000000),(54463/62500)), ((83193/200000),(168383/200000)), ((268859/500000),(109083/125000)), ((100829/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((112187/500000),(78591/100000)), ((285981/1000000),(696831/1000000)), ((3847/31250),(292089/500000)), ((544971/1000000),(223627/250000)), ((89047/125000),(1)), ((60639/500000),(8659/31250))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨12,11,false,(89343/100000)⟩, ⟨13,10,true,(123299/1000000)⟩,
   ⟨15,9,true,(143689/500000)⟩, ⟨17,8,false,(194821/250000)⟩,
   ⟨18,11,true,(17051/31250)⟩, ⟨19,10,false,(72009/125000)⟩,
   ⟨20,2,true,(268859/500000)⟩, ⟨20,4,false,(54463/62500)⟩]

def state6 : Box := [((15157/125000),(617111/1000000)), ((13229/125000),(135003/250000)), ((268859/500000),(54463/62500)), ((83193/200000),(168383/200000)), ((268859/500000),(54463/62500)), ((100829/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((112187/500000),(194821/250000)), ((143689/500000),(696831/1000000)), ((123299/1000000),(72009/125000)), ((17051/31250),(89343/100000)), ((89047/125000),(1)), ((60639/500000),(8659/31250))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨21,3,true,(416029/1000000)⟩, ⟨27,8,true,(44907/200000)⟩]

def state7 : Box := [((15157/125000),(617111/1000000)), ((13229/125000),(135003/250000)), ((268859/500000),(54463/62500)), ((416029/1000000),(168383/200000)), ((268859/500000),(54463/62500)), ((100829/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((44907/200000),(194821/250000)), ((143689/500000),(696831/1000000)), ((123299/1000000),(72009/125000)), ((17051/31250),(89343/100000)), ((89047/125000),(1)), ((60639/500000),(8659/31250))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmStage0.Coordinates
