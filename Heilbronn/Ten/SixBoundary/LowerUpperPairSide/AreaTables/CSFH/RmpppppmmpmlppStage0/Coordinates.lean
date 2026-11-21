module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlppStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_FH/rmpppppmmpmLpp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlppStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-58461/500000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(58461/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[2, 3]), ((-1),[0, 2]), ((1),[0]), ((-507863/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(507863/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-347/500),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-507863/1000000),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),false,(492137/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-347/500),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 5]), ((-1),[1, 5]), ((-310979/1000000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(310979/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((69607/100000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(30393/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor9 : Polynomial := [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5]), ((-351121/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(351121/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[5]), ((-1),[2, 5]), ((1),[2, 3]), ((-347/500),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((907/1000),[]), ((1),[3, 12])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-302847/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(302847/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-359463/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(359463/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11]), ((-6139/20000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(6139/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-95751/500000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(95751/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-74851/500000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(74851/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((1),[4, 7]), ((-1),[0, 4]), ((-1),[6]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor25 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[1, 3]), ((-1),[0, 1]), ((1),[0]), ((-340531/1000000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(340531/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-93/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-93/1000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3]), ((-93/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((1),[6, 11]), ((-1),[5, 6]), ((-1),[7, 10]), ((1),[5, 10]), ((-93/1000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]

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
   factor31_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,1,true,(26569/200000)⟩, ⟨1,3,true,(534979/1000000)⟩,
   ⟨2,0,false,(8511/40000)⟩, ⟨2,2,true,(788513/1000000)⟩,
   ⟨2,5,true,(56693/62500)⟩, ⟨3,3,true,(273751/500000)⟩,
   ⟨4,4,true,(788513/1000000)⟩, ⟨5,13,true,(124209/1000000)⟩]

def state0 : Box := [((119863/1000000),(8511/40000)), ((26569/200000),(72207/125000)), ((788513/1000000),(881577/1000000)), ((273751/500000),(907/1000)), ((788513/1000000),(881577/1000000)), ((56693/62500),(1)), ((21133/200000),(140679/250000)), ((128101/500000),(774649/1000000)), ((8207/25000),(788577/1000000)), ((212863/1000000),(164277/250000)), ((91009/500000),(579291/1000000)), ((233989/500000),(890073/1000000)), ((799743/1000000),(1)), ((124209/1000000),(549573/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,1,false,(285299/500000)⟩, ⟨7,3,false,(85901/100000)⟩,
   ⟨8,2,false,(218359/250000)⟩, ⟨8,3,true,(35247/62500)⟩,
   ⟨8,12,true,(927357/1000000)⟩, ⟨8,13,false,(419267/1000000)⟩,
   ⟨9,13,true,(35417/200000)⟩, ⟨10,3,true,(611927/1000000)⟩]

def state1 : Box := [((119863/1000000),(8511/40000)), ((26569/200000),(285299/500000)), ((788513/1000000),(218359/250000)), ((611927/1000000),(85901/100000)), ((788513/1000000),(881577/1000000)), ((56693/62500),(1)), ((21133/200000),(140679/250000)), ((128101/500000),(774649/1000000)), ((8207/25000),(788577/1000000)), ((212863/1000000),(164277/250000)), ((91009/500000),(579291/1000000)), ((233989/500000),(890073/1000000)), ((927357/1000000),(1)), ((35417/200000),(419267/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨11,4,false,(878641/1000000)⟩, ⟨12,6,false,(27833/50000)⟩,
   ⟨12,7,false,(193137/250000)⟩, ⟨13,9,false,(163831/250000)⟩,
   ⟨14,8,true,(408417/1000000)⟩, ⟨15,10,false,(252687/500000)⟩,
   ⟨15,13,true,(195733/1000000)⟩, ⟨16,10,true,(108791/500000)⟩]

def state2 : Box := [((119863/1000000),(8511/40000)), ((26569/200000),(285299/500000)), ((788513/1000000),(218359/250000)), ((611927/1000000),(85901/100000)), ((788513/1000000),(878641/1000000)), ((56693/62500),(1)), ((21133/200000),(27833/50000)), ((128101/500000),(193137/250000)), ((408417/1000000),(788577/1000000)), ((212863/1000000),(163831/250000)), ((108791/500000),(252687/500000)), ((233989/500000),(890073/1000000)), ((927357/1000000),(1)), ((195733/1000000),(419267/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨17,11,true,(51557/100000)⟩, ⟨18,9,false,(314691/500000)⟩,
   ⟨19,8,false,(24491/31250)⟩, ⟨20,11,false,(219081/250000)⟩,
   ⟨21,9,true,(243849/1000000)⟩, ⟨22,11,true,(619711/1000000)⟩,
   ⟨23,6,false,(545911/1000000)⟩, ⟨23,7,true,(331553/1000000)⟩]

def state3 : Box := [((119863/1000000),(8511/40000)), ((26569/200000),(285299/500000)), ((788513/1000000),(218359/250000)), ((611927/1000000),(85901/100000)), ((788513/1000000),(878641/1000000)), ((56693/62500),(1)), ((21133/200000),(545911/1000000)), ((331553/1000000),(193137/250000)), ((408417/1000000),(24491/31250)), ((243849/1000000),(314691/500000)), ((108791/500000),(252687/500000)), ((619711/1000000),(219081/250000)), ((927357/1000000),(1)), ((195733/1000000),(419267/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨24,4,false,(218359/250000)⟩, ⟨25,1,false,(17717/31250)⟩,
   ⟨26,0,true,(5023/40000)⟩, ⟨26,1,false,(87271/200000)⟩,
   ⟨27,1,true,(49423/250000)⟩, ⟨2,0,false,(205437/1000000)⟩,
   ⟨2,2,true,(12401/15625)⟩, ⟨2,5,true,(460069/500000)⟩]

def state4 : Box := [((5023/40000),(205437/1000000)), ((49423/250000),(87271/200000)), ((12401/15625),(218359/250000)), ((611927/1000000),(85901/100000)), ((788513/1000000),(218359/250000)), ((460069/500000),(1)), ((21133/200000),(545911/1000000)), ((331553/1000000),(193137/250000)), ((408417/1000000),(24491/31250)), ((243849/1000000),(314691/500000)), ((108791/500000),(252687/500000)), ((619711/1000000),(219081/250000)), ((927357/1000000),(1)), ((195733/1000000),(419267/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨4,4,true,(12401/15625)⟩, ⟨7,3,false,(209061/250000)⟩,
   ⟨8,2,false,(213701/250000)⟩, ⟨8,3,true,(323227/500000)⟩,
   ⟨8,12,true,(95317/100000)⟩, ⟨8,13,false,(385523/1000000)⟩,
   ⟨11,4,false,(866777/1000000)⟩, ⟨28,6,true,(21271/200000)⟩]

def state5 : Box := [((5023/40000),(205437/1000000)), ((49423/250000),(87271/200000)), ((12401/15625),(213701/250000)), ((323227/500000),(209061/250000)), ((12401/15625),(866777/1000000)), ((460069/500000),(1)), ((21271/200000),(545911/1000000)), ((331553/1000000),(193137/250000)), ((408417/1000000),(24491/31250)), ((243849/1000000),(314691/500000)), ((108791/500000),(252687/500000)), ((619711/1000000),(219081/250000)), ((95317/100000),(1)), ((195733/1000000),(385523/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨12,6,false,(59799/125000)⟩, ⟨12,7,false,(766783/1000000)⟩,
   ⟨14,8,true,(102771/250000)⟩, ⟨15,10,false,(466491/1000000)⟩,
   ⟨15,13,true,(218949/1000000)⟩, ⟨16,10,true,(219003/1000000)⟩,
   ⟨18,9,false,(606809/1000000)⟩, ⟨19,8,false,(76907/100000)⟩]

def state6 : Box := [((5023/40000),(205437/1000000)), ((49423/250000),(87271/200000)), ((12401/15625),(213701/250000)), ((323227/500000),(209061/250000)), ((12401/15625),(866777/1000000)), ((460069/500000),(1)), ((21271/200000),(59799/125000)), ((331553/1000000),(766783/1000000)), ((102771/250000),(76907/100000)), ((243849/1000000),(606809/1000000)), ((219003/1000000),(466491/1000000)), ((619711/1000000),(219081/250000)), ((95317/100000),(1)), ((218949/1000000),(385523/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨20,11,false,(871137/1000000)⟩, ⟨21,9,true,(256959/1000000)⟩,
   ⟨29,8,true,(55479/125000)⟩, ⟨22,11,true,(337269/500000)⟩,
   ⟨23,7,true,(170081/500000)⟩, ⟨24,4,false,(213701/250000)⟩,
   ⟨26,0,true,(17691/125000)⟩, ⟨26,1,false,(402111/1000000)⟩]

def state7 : Box := [((17691/125000),(205437/1000000)), ((49423/250000),(402111/1000000)), ((12401/15625),(213701/250000)), ((323227/500000),(209061/250000)), ((12401/15625),(213701/250000)), ((460069/500000),(1)), ((21271/200000),(59799/125000)), ((170081/500000),(766783/1000000)), ((55479/125000),(76907/100000)), ((256959/1000000),(606809/1000000)), ((219003/1000000),(466491/1000000)), ((337269/500000),(871137/1000000)), ((95317/100000),(1)), ((218949/1000000),(385523/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨27,1,true,(2677/12500)⟩, ⟨2,0,false,(94059/500000)⟩,
   ⟨2,2,true,(808413/1000000)⟩, ⟨2,5,true,(95341/100000)⟩,
   ⟨4,4,true,(808413/1000000)⟩, ⟨7,3,false,(810951/1000000)⟩,
   ⟨8,2,false,(421453/500000)⟩, ⟨8,3,true,(44023/62500)⟩]

def state8 : Box := [((17691/125000),(94059/500000)), ((2677/12500),(402111/1000000)), ((808413/1000000),(421453/500000)), ((44023/62500),(810951/1000000)), ((808413/1000000),(213701/250000)), ((95341/100000),(1)), ((21271/200000),(59799/125000)), ((170081/500000),(766783/1000000)), ((55479/125000),(76907/100000)), ((256959/1000000),(606809/1000000)), ((219003/1000000),(466491/1000000)), ((337269/500000),(871137/1000000)), ((95317/100000),(1)), ((218949/1000000),(385523/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨8,12,true,(974819/1000000)⟩, ⟨8,13,false,(81383/250000)⟩,
   ⟨11,4,false,(212737/250000)⟩, ⟨28,6,true,(27083/250000)⟩,
   ⟨12,6,false,(231591/500000)⟩, ⟨12,7,false,(380573/500000)⟩,
   ⟨15,10,false,(37819/100000)⟩, ⟨15,13,true,(59403/250000)⟩]

def state9 : Box := [((17691/125000),(94059/500000)), ((2677/12500),(402111/1000000)), ((808413/1000000),(421453/500000)), ((44023/62500),(810951/1000000)), ((808413/1000000),(212737/250000)), ((95341/100000),(1)), ((27083/250000),(231591/500000)), ((170081/500000),(380573/500000)), ((55479/125000),(76907/100000)), ((256959/1000000),(606809/1000000)), ((219003/1000000),(37819/100000)), ((337269/500000),(871137/1000000)), ((974819/1000000),(1)), ((59403/250000),(81383/250000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨16,10,true,(223073/1000000)⟩, ⟨17,10,true,(113389/500000)⟩,
   ⟨17,11,true,(692567/1000000)⟩, ⟨18,9,false,(574121/1000000)⟩,
   ⟨30,8,false,(75741/100000)⟩, ⟨19,8,false,(188631/250000)⟩,
   ⟨20,11,false,(13502/15625)⟩, ⟨21,9,true,(277173/1000000)⟩]

def state10 : Box := [((17691/125000),(94059/500000)), ((2677/12500),(402111/1000000)), ((808413/1000000),(421453/500000)), ((44023/62500),(810951/1000000)), ((808413/1000000),(212737/250000)), ((95341/100000),(1)), ((27083/250000),(231591/500000)), ((170081/500000),(380573/500000)), ((55479/125000),(188631/250000)), ((277173/1000000),(574121/1000000)), ((113389/500000),(37819/100000)), ((692567/1000000),(13502/15625)), ((974819/1000000),(1)), ((59403/250000),(81383/250000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut :=
  [⟨29,8,true,(47187/100000)⟩, ⟨22,10,true,(125757/500000)⟩,
   ⟨22,11,true,(771111/1000000)⟩, ⟨23,7,true,(360107/1000000)⟩,
   ⟨31,7,false,(178793/250000)⟩, ⟨24,4,false,(421453/500000)⟩]

def state11 : Box := [((17691/125000),(94059/500000)), ((2677/12500),(402111/1000000)), ((808413/1000000),(421453/500000)), ((44023/62500),(810951/1000000)), ((808413/1000000),(421453/500000)), ((95341/100000),(1)), ((27083/250000),(231591/500000)), ((360107/1000000),(178793/250000)), ((47187/100000),(188631/250000)), ((277173/1000000),(574121/1000000)), ((125757/500000),(37819/100000)), ((771111/1000000),(13502/15625)), ((974819/1000000),(1)), ((59403/250000),(81383/250000))]

theorem cuts11_checked : refineBox factors state10 cuts11 = some state11 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state11.Holds phys := by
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
  exact refineBox_sound h10 hf cuts11_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlppStage0.Coordinates
