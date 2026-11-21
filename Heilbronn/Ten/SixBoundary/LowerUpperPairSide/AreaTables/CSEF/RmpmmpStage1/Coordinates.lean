module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight

/-! The coordinate refinements following CS_EF/rmpmmp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmpStage1.Coordinates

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

def factor1 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12]), ((-31899/100000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),true,(31899/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[5]), ((-1),[0]), ((-411141/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(411141/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-301111/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(301111/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[2]), ((1),[1]), ((287839/500000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(287839/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-5081/31250),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(5081/31250)⟩ : Endpoint) (by decide +kernel)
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

def factor9 : Polynomial := [((153/500),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((721/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-57611/500000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(57611/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((320423/500000),[]), ((1),[3, 8])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(179577/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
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

def factor15 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((907/1000),[]), ((1),[3, 10])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5]), ((212329/500000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(212329/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-179577/500000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(179577/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[8, 11]), ((-1),[2, 11]), ((-1),[9, 10]), ((1),[2, 9]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[8, 11]), ((-1),[8]), ((-1),[4, 11]), ((-1),[9, 10]), ((1),[4, 9]), ((1),[10]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-157007/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(157007/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-204553/500000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(204553/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-28187/125000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(28187/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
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

def factor24 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((1),[8, 13]), ((-1),[0, 8]), ((-1),[9, 12]), ((1),[0, 12]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8]), ((43779/100000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),false,(43779/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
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

def factor29 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor30 : Polynomial := [((1),[2, 13]), ((-1),[13]), ((1),[3, 12]), ((-1),[1, 3]), ((-449/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hc := S.domain.quad_checked hs (q := (1,2,9,3)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]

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
   factor30_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(136187/1000000)⟩, ⟨1,0,false,(185277/500000)⟩,
   ⟨1,1,true,(37697/250000)⟩, ⟨2,13,true,(53897/200000)⟩,
   ⟨3,0,false,(341803/1000000)⟩, ⟨4,4,true,(37697/250000)⟩,
   ⟨5,2,true,(550699/1000000)⟩, ⟨6,2,false,(163777/200000)⟩]

def state0 : Box := [((136187/1000000),(341803/1000000)), ((37697/250000),(243207/1000000)), ((550699/1000000),(163777/200000)), ((634209/1000000),(47059/62500)), ((37697/250000),(243207/1000000)), ((310801/500000),(47059/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((15061/31250),(827129/1000000)), ((69103/500000),(125319/250000)), ((164629/500000),(131087/200000)), ((704161/1000000),(429223/500000)), ((770931/1000000),(1)), ((53897/200000),(143733/250000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,13,false,(280741/500000)⟩, ⟨8,2,false,(807637/1000000)⟩,
   ⟨8,12,true,(417511/500000)⟩, ⟨8,13,false,(136489/250000)⟩,
   ⟨9,2,false,(155807/200000)⟩, ⟨9,4,false,(22571/100000)⟩,
   ⟨10,5,false,(746301/1000000)⟩, ⟨11,9,true,(91701/500000)⟩]

def state1 : Box := [((136187/1000000),(341803/1000000)), ((37697/250000),(243207/1000000)), ((550699/1000000),(155807/200000)), ((634209/1000000),(47059/62500)), ((37697/250000),(22571/100000)), ((310801/500000),(746301/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((15061/31250),(827129/1000000)), ((91701/500000),(125319/250000)), ((164629/500000),(131087/200000)), ((704161/1000000),(429223/500000)), ((417511/500000),(1)), ((53897/200000),(136489/250000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨12,8,false,(807637/1000000)⟩, ⟨13,9,false,(480731/1000000)⟩,
   ⟨14,8,false,(49993/62500)⟩, ⟨15,11,false,(846851/1000000)⟩,
   ⟨16,10,false,(306503/500000)⟩, ⟨17,10,false,(584343/1000000)⟩,
   ⟨18,8,true,(531593/1000000)⟩, ⟨19,10,true,(336093/1000000)⟩]

def state2 : Box := [((136187/1000000),(341803/1000000)), ((37697/250000),(243207/1000000)), ((550699/1000000),(155807/200000)), ((634209/1000000),(47059/62500)), ((37697/250000),(22571/100000)), ((310801/500000),(746301/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((531593/1000000),(49993/62500)), ((91701/500000),(480731/1000000)), ((336093/1000000),(584343/1000000)), ((704161/1000000),(846851/1000000)), ((417511/500000),(1)), ((53897/200000),(136489/250000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨20,10,true,(4613/12500)⟩, ⟨21,8,true,(279947/500000)⟩,
   ⟨22,10,true,(94071/250000)⟩, ⟨23,9,false,(116501/250000)⟩,
   ⟨24,11,true,(143869/200000)⟩, ⟨25,9,false,(53249/125000)⟩,
   ⟨26,9,true,(19087/100000)⟩, ⟨27,3,false,(746301/1000000)⟩]

def state3 : Box := [((136187/1000000),(341803/1000000)), ((37697/250000),(243207/1000000)), ((550699/1000000),(155807/200000)), ((634209/1000000),(746301/1000000)), ((37697/250000),(22571/100000)), ((310801/500000),(746301/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((279947/500000),(49993/62500)), ((19087/100000),(53249/125000)), ((94071/250000),(584343/1000000)), ((143869/200000),(846851/1000000)), ((417511/500000),(1)), ((53897/200000),(136489/250000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨27,5,true,(634209/1000000)⟩, ⟨28,1,false,(22571/100000)⟩,
   ⟨29,3,true,(638243/1000000)⟩, ⟨0,0,true,(14803/100000)⟩,
   ⟨1,0,false,(83567/250000)⟩, ⟨1,1,true,(155447/1000000)⟩,
   ⟨2,13,true,(12261/40000)⟩, ⟨4,4,true,(155447/1000000)⟩]

def state4 : Box := [((14803/100000),(83567/250000)), ((155447/1000000),(22571/100000)), ((550699/1000000),(155807/200000)), ((638243/1000000),(746301/1000000)), ((155447/1000000),(22571/100000)), ((634209/1000000),(746301/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((279947/500000),(49993/62500)), ((19087/100000),(53249/125000)), ((94071/250000),(584343/1000000)), ((143869/200000),(846851/1000000)), ((417511/500000),(1)), ((12261/40000),(136489/250000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨5,2,true,(279459/500000)⟩, ⟨8,12,true,(108087/125000)⟩,
   ⟨8,13,false,(16733/31250)⟩, ⟨9,2,false,(748879/1000000)⟩,
   ⟨9,4,false,(220023/1000000)⟩, ⟨10,5,false,(148869/200000)⟩,
   ⟨11,9,true,(97081/500000)⟩, ⟨12,8,false,(788529/1000000)⟩]

def state5 : Box := [((14803/100000),(83567/250000)), ((155447/1000000),(22571/100000)), ((279459/500000),(748879/1000000)), ((638243/1000000),(746301/1000000)), ((155447/1000000),(220023/1000000)), ((634209/1000000),(148869/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((279947/500000),(788529/1000000)), ((97081/500000),(53249/125000)), ((94071/250000),(584343/1000000)), ((143869/200000),(846851/1000000)), ((108087/125000),(1)), ((12261/40000),(16733/31250))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨12,13,false,(534989/1000000)⟩, ⟨14,8,false,(96347/125000)⟩,
   ⟨15,11,false,(41497/50000)⟩, ⟨17,10,false,(569757/1000000)⟩,
   ⟨18,8,true,(577231/1000000)⟩, ⟨20,10,true,(95267/250000)⟩,
   ⟨24,11,true,(364373/500000)⟩, ⟨25,9,false,(101409/250000)⟩]

def state6 : Box := [((14803/100000),(83567/250000)), ((155447/1000000),(22571/100000)), ((279459/500000),(748879/1000000)), ((638243/1000000),(746301/1000000)), ((155447/1000000),(220023/1000000)), ((634209/1000000),(148869/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((577231/1000000),(96347/125000)), ((97081/500000),(101409/250000)), ((95267/250000),(569757/1000000)), ((364373/500000),(41497/50000)), ((108087/125000),(1)), ((12261/40000),(534989/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨26,9,true,(198747/1000000)⟩, ⟨27,3,false,(148869/200000)⟩,
   ⟨27,5,true,(638243/1000000)⟩, ⟨28,1,false,(220023/1000000)⟩,
   ⟨29,3,true,(160441/250000)⟩, ⟨0,0,true,(31343/200000)⟩,
   ⟨1,0,false,(160831/500000)⟩, ⟨1,1,true,(79131/500000)⟩]

def state7 : Box := [((31343/200000),(160831/500000)), ((79131/500000),(220023/1000000)), ((279459/500000),(748879/1000000)), ((160441/250000),(148869/200000)), ((155447/1000000),(220023/1000000)), ((638243/1000000),(148869/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((577231/1000000),(96347/125000)), ((198747/1000000),(101409/250000)), ((95267/250000),(569757/1000000)), ((364373/500000),(41497/50000)), ((108087/125000),(1)), ((12261/40000),(534989/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨2,13,true,(316881/1000000)⟩, ⟨4,4,true,(79131/500000)⟩,
   ⟨5,2,true,(562793/1000000)⟩, ⟨8,12,true,(873861/1000000)⟩,
   ⟨8,13,false,(33227/62500)⟩, ⟨9,2,false,(736143/1000000)⟩,
   ⟨9,4,false,(108901/500000)⟩, ⟨10,5,false,(92883/125000)⟩]

def state8 : Box := [((31343/200000),(160831/500000)), ((79131/500000),(220023/1000000)), ((562793/1000000),(736143/1000000)), ((160441/250000),(148869/200000)), ((79131/500000),(108901/500000)), ((638243/1000000),(92883/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((577231/1000000),(96347/125000)), ((198747/1000000),(101409/250000)), ((95267/250000),(569757/1000000)), ((364373/500000),(41497/50000)), ((873861/1000000),(1)), ((316881/1000000),(33227/62500))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨11,9,true,(199387/1000000)⟩, ⟨12,13,false,(524367/1000000)⟩,
   ⟨14,8,false,(151601/200000)⟩, ⟨15,11,false,(827743/1000000)⟩,
   ⟨17,10,false,(113413/200000)⟩, ⟨18,8,true,(146523/250000)⟩,
   ⟨20,10,true,(48119/125000)⟩, ⟨24,11,true,(366299/500000)⟩]

def state9 : Box := [((31343/200000),(160831/500000)), ((79131/500000),(220023/1000000)), ((562793/1000000),(736143/1000000)), ((160441/250000),(148869/200000)), ((79131/500000),(108901/500000)), ((638243/1000000),(92883/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((146523/250000),(151601/200000)), ((199387/1000000),(101409/250000)), ((48119/125000),(113413/200000)), ((366299/500000),(827743/1000000)), ((873861/1000000),(1)), ((316881/1000000),(524367/1000000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨25,9,false,(391069/1000000)⟩, ⟨26,9,true,(50629/250000)⟩,
   ⟨27,3,false,(92883/125000)⟩, ⟨27,5,true,(160441/250000)⟩,
   ⟨28,1,false,(108901/500000)⟩, ⟨30,12,true,(875039/1000000)⟩,
   ⟨29,3,true,(64391/100000)⟩]

def state10 : Box := [((31343/200000),(160831/500000)), ((79131/500000),(108901/500000)), ((562793/1000000),(736143/1000000)), ((64391/100000),(92883/125000)), ((79131/500000),(108901/500000)), ((160441/250000),(92883/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((146523/250000),(151601/200000)), ((50629/250000),(391069/1000000)), ((48119/125000),(113413/200000)), ((366299/500000),(827743/1000000)), ((875039/1000000),(1)), ((316881/1000000),(524367/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmpStage1.Coordinates
