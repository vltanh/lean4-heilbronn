module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight

/-! The coordinate refinements following AB_SE/rmpppm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12]), ((-217459/500000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,9),true,(217459/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hb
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

def factor2 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-401687/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(401687/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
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

def factor5 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-381357/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(381357/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2]), ((-1),[1]), ((-212113/500000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(212113/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[2, 5]), ((-1),[1, 5]), ((-381357/1000000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(381357/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-177601/500000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(177601/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-7372/15625),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),false,(8253/15625)⟩ : Endpoint) (by decide +kernel)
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

def factor11 : Polynomial := [((-139343/200000),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(60657/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-83/500),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(83/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-314777/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(314777/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-53099/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(53099/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-16173/50000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(16173/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-175611/1000000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(175611/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-64389/500000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(64389/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[8, 11]), ((-1),[3, 8]), ((-1),[11]), ((-1),[9, 10]), ((1),[9]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8]), ((-16609/100000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(16609/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10]), ((-17991/100000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(17991/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-82261/250000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(82261/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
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

def factor26 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor27 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor28 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-449/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hc := S.domain.quad_checked hs (q := (0,2,9,8)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor29 : Polynomial := [((1),[2, 13]), ((-1),[13]), ((1),[3, 12]), ((-1),[1, 3]), ((-449/1000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hc := S.domain.quad_checked hs (q := (1,2,9,3)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor30 : Polynomial := [((1),[2, 5]), ((-1),[1, 5]), ((-1),[2, 3]), ((1),[1, 3])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hc := S.contact_orders.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Box.lower,Box.upper,box,max_def] at hc ⊢
  linarith only [hc]

def factor31 : Polynomial := [((881577/1000000),[]), ((-1),[2])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := S.contact_band_bounds (eLo := (88717/200000)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor32 : Polynomial := [((881577/1000000),[]), ((-1),[4])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := S.contact_band_bounds (eLo := (88717/200000)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.2.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor33 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hd := Bracket.read_sound hs (b := (1,3,8)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 2 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor34 : Polynomial := [((1),[2, 3]), ((-1),[0, 2]), ((1),[0]), ((-347/500),[])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5]), ((-140591/1000000),[])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),true,(140591/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hb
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
  [⟨0,0,true,(20463/100000)⟩, ⟨1,1,true,(58463/500000)⟩,
   ⟨2,13,false,(505313/1000000)⟩, ⟨3,4,true,(58463/500000)⟩,
   ⟨4,13,true,(60789/500000)⟩, ⟨5,1,false,(14419/31250)⟩,
   ⟨5,2,true,(107477/200000)⟩, ⟨5,3,true,(31159/62500)⟩]

def state0 : Box := [((20463/100000),(168467/200000)), ((58463/500000),(14419/31250)), ((107477/200000),(881867/1000000)), ((31159/62500),(907/1000)), ((58463/500000),(881867/1000000)), ((88717/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(322787/500000)), ((119811/1000000),(9507/12500)), ((90037/500000),(907/1000)), ((4883/40000),(781161/1000000)), ((557493/1000000),(1)), ((60789/500000),(505313/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,1,false,(457641/1000000)⟩, ⟨6,2,true,(16911/31250)⟩,
   ⟨7,5,true,(31159/62500)⟩, ⟨8,3,true,(523811/1000000)⟩,
   ⟨8,12,true,(626919/1000000)⟩, ⟨8,13,false,(504767/1000000)⟩,
   ⟨9,4,true,(23663/50000)⟩, ⟨10,2,false,(881593/1000000)⟩]

def state1 : Box := [((20463/100000),(168467/200000)), ((58463/500000),(457641/1000000)), ((16911/31250),(881593/1000000)), ((523811/1000000),(907/1000)), ((23663/50000),(881867/1000000)), ((31159/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(322787/500000)), ((119811/1000000),(9507/12500)), ((90037/500000),(907/1000)), ((4883/40000),(781161/1000000)), ((626919/1000000),(1)), ((60789/500000),(504767/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨10,12,true,(705193/1000000)⟩, ⟨11,4,true,(105729/200000)⟩,
   ⟨12,9,true,(217087/1000000)⟩, ⟨13,8,false,(299613/500000)⟩,
   ⟨14,9,false,(47447/62500)⟩, ⟨15,8,true,(58463/500000)⟩,
   ⟨16,10,true,(145667/500000)⟩, ⟨17,11,true,(28707/125000)⟩]

def state2 : Box := [((20463/100000),(168467/200000)), ((58463/500000),(457641/1000000)), ((16911/31250),(881593/1000000)), ((523811/1000000),(907/1000)), ((105729/200000),(881867/1000000)), ((31159/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((58463/500000),(299613/500000)), ((217087/1000000),(47447/62500)), ((145667/500000),(907/1000)), ((28707/125000),(781161/1000000)), ((705193/1000000),(1)), ((60789/500000),(504767/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨18,10,false,(868461/1000000)⟩, ⟨19,11,false,(48729/62500)⟩,
   ⟨20,9,false,(357497/500000)⟩, ⟨21,11,false,(143717/200000)⟩,
   ⟨22,10,true,(90487/250000)⟩, ⟨23,10,true,(443059/1000000)⟩,
   ⟨23,11,false,(83323/125000)⟩, ⟨24,10,false,(98597/125000)⟩]

def state3 : Box := [((20463/100000),(168467/200000)), ((58463/500000),(457641/1000000)), ((16911/31250),(881593/1000000)), ((523811/1000000),(907/1000)), ((105729/200000),(881867/1000000)), ((31159/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((58463/500000),(299613/500000)), ((217087/1000000),(357497/500000)), ((443059/1000000),(98597/125000)), ((28707/125000),(83323/125000)), ((705193/1000000),(1)), ((60789/500000),(504767/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨25,9,false,(141973/200000)⟩, ⟨26,5,true,(523811/1000000)⟩,
   ⟨27,4,false,(881593/1000000)⟩, ⟨28,11,true,(270523/1000000)⟩,
   ⟨29,3,true,(32797/62500)⟩, ⟨30,5,true,(32797/62500)⟩,
   ⟨31,2,false,(881577/1000000)⟩, ⟨32,4,false,(881577/1000000)⟩]

def state4 : Box := [((20463/100000),(168467/200000)), ((58463/500000),(457641/1000000)), ((16911/31250),(881577/1000000)), ((32797/62500),(907/1000)), ((105729/200000),(881577/1000000)), ((32797/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((58463/500000),(299613/500000)), ((217087/1000000),(141973/200000)), ((443059/1000000),(98597/125000)), ((270523/1000000),(83323/125000)), ((705193/1000000),(1)), ((60789/500000),(504767/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨33,1,false,(201211/500000)⟩, ⟨33,3,true,(613769/1000000)⟩,
   ⟨0,0,true,(9697/25000)⟩, ⟨1,0,false,(7689/10000)⟩,
   ⟨1,1,true,(15193/100000)⟩, ⟨1,5,true,(30949/50000)⟩,
   ⟨34,3,true,(630491/1000000)⟩, ⟨4,13,true,(63729/500000)⟩]

def state5 : Box := [((9697/25000),(7689/10000)), ((15193/100000),(201211/500000)), ((16911/31250),(881577/1000000)), ((630491/1000000),(907/1000)), ((105729/200000),(881577/1000000)), ((30949/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((58463/500000),(299613/500000)), ((217087/1000000),(141973/200000)), ((443059/1000000),(98597/125000)), ((270523/1000000),(83323/125000)), ((705193/1000000),(1)), ((63729/500000),(504767/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨5,2,true,(572389/1000000)⟩, ⟨6,2,true,(144039/250000)⟩,
   ⟨8,13,false,(97633/200000)⟩, ⟨10,2,false,(8807/10000)⟩,
   ⟨10,12,true,(738253/1000000)⟩, ⟨11,4,true,(588887/1000000)⟩,
   ⟨12,9,true,(227781/1000000)⟩, ⟨13,8,false,(596203/1000000)⟩]

def state6 : Box := [((9697/25000),(7689/10000)), ((15193/100000),(201211/500000)), ((144039/250000),(8807/10000)), ((630491/1000000),(907/1000)), ((588887/1000000),(881577/1000000)), ((30949/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((58463/500000),(596203/1000000)), ((227781/1000000),(141973/200000)), ((443059/1000000),(98597/125000)), ((270523/1000000),(83323/125000)), ((738253/1000000),(1)), ((63729/500000),(97633/200000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨15,8,true,(15193/100000)⟩, ⟨35,9,false,(631289/1000000)⟩,
   ⟨36,8,true,(196609/1000000)⟩, ⟨23,10,true,(126853/250000)⟩,
   ⟨23,11,false,(285719/500000)⟩, ⟨24,10,false,(394101/500000)⟩,
   ⟨25,9,false,(124141/200000)⟩, ⟨26,5,true,(630491/1000000)⟩]

def state7 : Box := [((9697/25000),(7689/10000)), ((15193/100000),(201211/500000)), ((144039/250000),(8807/10000)), ((630491/1000000),(907/1000)), ((588887/1000000),(881577/1000000)), ((630491/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((196609/1000000),(596203/1000000)), ((227781/1000000),(124141/200000)), ((126853/250000),(394101/500000)), ((270523/1000000),(285719/500000)), ((738253/1000000),(1)), ((63729/500000),(97633/200000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨27,2,true,(588887/1000000)⟩, ⟨27,4,false,(8807/10000)⟩,
   ⟨28,11,true,(6423/20000)⟩, ⟨33,3,true,(319551/500000)⟩,
   ⟨0,0,true,(19953/50000)⟩, ⟨1,1,true,(154757/1000000)⟩,
   ⟨34,3,true,(64171/100000)⟩, ⟨4,13,true,(128109/1000000)⟩]

def state8 : Box := [((19953/50000),(7689/10000)), ((154757/1000000),(201211/500000)), ((588887/1000000),(8807/10000)), ((64171/100000),(907/1000)), ((588887/1000000),(8807/10000)), ((630491/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((196609/1000000),(596203/1000000)), ((227781/1000000),(124141/200000)), ((126853/250000),(394101/500000)), ((6423/20000),(285719/500000)), ((738253/1000000),(1)), ((128109/1000000),(97633/200000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨8,13,false,(121691/250000)⟩, ⟨10,2,false,(4403/5000)⟩,
   ⟨10,12,true,(74949/100000)⟩, ⟨11,4,true,(118809/200000)⟩,
   ⟨12,9,true,(228699/1000000)⟩, ⟨13,8,false,(297933/500000)⟩,
   ⟨35,9,false,(75207/125000)⟩, ⟨36,8,true,(202237/1000000)⟩]

def state9 : Box := [((19953/50000),(7689/10000)), ((154757/1000000),(201211/500000)), ((588887/1000000),(4403/5000)), ((64171/100000),(907/1000)), ((118809/200000),(8807/10000)), ((630491/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((202237/1000000),(297933/500000)), ((228699/1000000),(75207/125000)), ((126853/250000),(394101/500000)), ((6423/20000),(285719/500000)), ((74949/100000),(1)), ((128109/1000000),(121691/250000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨23,10,true,(22263/40000)⟩, ⟨23,11,false,(5697/10000)⟩,
   ⟨24,10,false,(787657/1000000)⟩, ⟨26,5,true,(64171/100000)⟩,
   ⟨27,2,true,(118809/200000)⟩, ⟨27,4,false,(4403/5000)⟩,
   ⟨28,11,true,(64987/200000)⟩]

def state10 : Box := [((19953/50000),(7689/10000)), ((154757/1000000),(201211/500000)), ((118809/200000),(4403/5000)), ((64171/100000),(907/1000)), ((118809/200000),(4403/5000)), ((64171/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((202237/1000000),(297933/500000)), ((228699/1000000),(75207/125000)), ((22263/40000),(787657/1000000)), ((64987/200000),(5697/10000)), ((74949/100000),(1)), ((128109/1000000),(121691/250000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage0.Coordinates
