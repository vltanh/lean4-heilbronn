module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmpmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following BC_EF/rppmpm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmpmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0]), ((48607/125000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),false,(48607/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4]), ((77837/200000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),false,(77837/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-5961/15625),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(5961/15625)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-357807/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(357807/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12]), ((-304323/500000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(304323/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((295447/1000000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(704553/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[5]), ((-1),[0]), ((-31557/40000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(31557/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-75839/250000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(75839/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[2]), ((-1),[1]), ((-56949/100000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(56949/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-325849/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(325849/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1]), ((-151263/250000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(151263/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((274223/1000000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(725777/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((430889/1000000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(569111/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[5]), ((-1),[2, 5]), ((1),[2, 3]), ((-784871/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(784871/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((907/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-327151/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(327151/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((10737/20000),[]), ((1),[3, 12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(9263/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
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

def factor19 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-235993/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(235993/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-289751/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(289751/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((663169/1000000),[]), ((1),[3, 8])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(336831/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-157859/500000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(157859/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[5, 8]), ((1),[0, 8]), ((42223/100000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),false,(42223/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-323449/1000000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(323449/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-452663/1000000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(452663/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-133477/500000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(133477/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-36679/100000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(36679/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-1),[5, 10]), ((1),[0, 10]), ((226713/500000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),false,(226713/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-354603/1000000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(354603/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-341431/1000000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(341431/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-240497/1000000),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(240497/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-943/8000),[])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(943/8000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((44909/250000),[])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),false,(44909/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12]), ((-93/1000),[])]

theorem factor37_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3]), ((-94679/250000),[])]

theorem factor38_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(94679/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-333763/1000000),[])]

theorem factor39_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(333763/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((551/1000),[]), ((-1),[9]), ((-1),[5, 8]), ((1),[3, 8])]

theorem factor40_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor40.eval phys := by
  unfold factor40
  have hc := S.domain.quad_checked hs (q := (3,4,5,7)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor41 : Polynomial := [((1),[1]), ((-21139/200000),[])]

theorem factor41_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := S.contact_band_bounds (eLo := (415943/1000000)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor42 : Polynomial := [((881577/1000000),[]), ((-1),[2])]

theorem factor42_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := S.contact_band_bounds (eLo := (415943/1000000)) (eHi := (907/1000))
    (bLo := (21139/200000)) (cHi := (881577/1000000)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.2.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor43 : Polynomial := [((1),[11]), ((-1),[9]), ((-72791/258736),[])]

theorem factor43_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor43.eval phys := by
  unfold factor43
  obtain ⟨_,hah,_,_,hbc,_,_,_,_,_⟩ := S.anchors
  have hp := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hp
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hp
  have hq := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(125373/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hq
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hq
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hq
  have hu := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(48513/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hu
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hu
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
  have hd : ((218373/1000000) : ℝ) ≤ (c-b)*(((X 2).2-(X 1).2)) := by nlinarith only [hp,hq]
  have hm : c-b ≤ ((48513/62500) : ℝ) := by linarith only [hu]
  have hx := distance_of_clearance (by norm_num : (0:ℝ) < (218373/1000000)) (sub_pos.mpr hbc) hm hd
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hx ⊢
  linarith only [hx]

def factor44 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor44_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor44.eval phys := by
  unfold factor44
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor45 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor45_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor45.eval phys := by
  unfold factor45
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor46 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-93/1000),[])]

theorem factor46_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor46.eval phys := by
  unfold factor46
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor47 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((178039/200000),[]), ((1),[3, 10])]

theorem factor47_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor47.eval phys := by
  unfold factor47
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(21961/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor48 : Polynomial := [((1),[8, 11]), ((-1),[1, 11]), ((-1),[9, 10]), ((1),[1, 9]), ((-93/1000),[])]

theorem factor48_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor48.eval phys := by
  unfold factor48
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor49 : Polynomial := [((1),[8, 11]), ((-1),[8]), ((-1),[4, 11]), ((-1),[9, 10]), ((1),[4, 9]), ((1),[10]), ((-93/1000),[])]

theorem factor49_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor49.eval phys := by
  unfold factor49
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor50 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor50_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor50.eval phys := by
  unfold factor50
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor51 : Polynomial := [((907/1000),[12]), ((-12729597/16171000),[2]), ((-3441403/16171000),[])]

theorem factor51_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor51.eval phys := by
  unfold factor51
  have hbl : (105659/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (881867/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((48513/62500) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (119813/1000000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor52 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor52_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor52.eval phys := by
  unfold factor52
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor53 : Polynomial := [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9]), ((-102431/1000000),[])]

theorem factor53_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor53.eval phys := by
  unfold factor53
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,9),true,(102431/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53]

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
   factor47_nonneg S hbox hs,
   factor48_nonneg S hbox hs,
   factor49_nonneg S hbox hs,
   factor50_nonneg S hbox hs,
   factor51_nonneg S hbox hs,
   factor52_nonneg S hbox hs,
   factor53_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,false,(48207/125000)⟩, ⟨1,1,false,(56717/100000)⟩,
   ⟨2,2,true,(216717/500000)⟩, ⟨2,5,true,(27621/50000)⟩,
   ⟨3,3,true,(23881/50000)⟩, ⟨3,13,false,(549193/1000000)⟩,
   ⟨4,12,true,(609117/1000000)⟩, ⟨5,0,false,(10957/40000)⟩]

def state0 : Box := [((119811/1000000),(10957/40000)), ((105659/1000000),(56717/100000)), ((216717/500000),(881867/1000000)), ((23881/50000),(907/1000)), ((105659/1000000),(881867/1000000)), ((27621/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((609117/1000000),(1)), ((119813/1000000),(549193/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,4,false,(245433/500000)⟩, ⟨6,0,false,(8443/40000)⟩,
   ⟨6,5,true,(14199/15625)⟩, ⟨7,1,false,(547407/1000000)⟩,
   ⟨7,2,true,(440119/1000000)⟩, ⟨8,1,false,(312377/1000000)⟩,
   ⟨8,2,true,(675149/1000000)⟩, ⟨9,3,true,(242079/500000)⟩]

def state1 : Box := [((119811/1000000),(8443/40000)), ((105659/1000000),(312377/1000000)), ((675149/1000000),(881867/1000000)), ((242079/500000),(907/1000)), ((105659/1000000),(245433/500000)), ((14199/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((609117/1000000),(1)), ((119813/1000000),(549193/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨9,13,false,(108531/200000)⟩, ⟨10,12,true,(710711/1000000)⟩,
   ⟨11,4,false,(453819/1000000)⟩, ⟨12,12,true,(820597/1000000)⟩,
   ⟨13,4,false,(101461/250000)⟩, ⟨14,3,true,(8517/12500)⟩,
   ⟨15,3,false,(56673/62500)⟩, ⟨16,4,true,(271441/1000000)⟩]

def state2 : Box := [((119811/1000000),(8443/40000)), ((105659/1000000),(312377/1000000)), ((675149/1000000),(881867/1000000)), ((8517/12500),(56673/62500)), ((271441/1000000),(101461/250000)), ((14199/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((820597/1000000),(1)), ((119813/1000000),(108531/200000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨17,13,false,(294019/1000000)⟩, ⟨18,3,false,(904459/1000000)⟩,
   ⟨19,9,true,(304033/1000000)⟩, ⟨20,8,false,(157681/250000)⟩,
   ⟨21,9,false,(569507/1000000)⟩, ⟨22,8,true,(358693/1000000)⟩,
   ⟨23,8,false,(75651/125000)⟩, ⟨24,8,false,(149659/250000)⟩]

def state3 : Box := [((119811/1000000),(8443/40000)), ((105659/1000000),(312377/1000000)), ((675149/1000000),(881867/1000000)), ((8517/12500),(904459/1000000)), ((271441/1000000),(101461/250000)), ((14199/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((358693/1000000),(149659/250000)), ((304033/1000000),(569507/1000000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((820597/1000000),(1)), ((119813/1000000),(294019/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨25,11,true,(145793/250000)⟩, ⟨26,10,false,(660359/1000000)⟩,
   ⟨27,11,false,(414041/500000)⟩, ⟨28,10,true,(416717/1000000)⟩,
   ⟨29,10,false,(162481/250000)⟩, ⟨30,10,true,(450137/1000000)⟩,
   ⟨31,10,false,(612527/1000000)⟩, ⟨32,8,true,(396559/1000000)⟩]

def state4 : Box := [((119811/1000000),(8443/40000)), ((105659/1000000),(312377/1000000)), ((675149/1000000),(881867/1000000)), ((8517/12500),(904459/1000000)), ((271441/1000000),(101461/250000)), ((14199/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((396559/1000000),(149659/250000)), ((304033/1000000),(569507/1000000)), ((450137/1000000),(612527/1000000)), ((145793/250000),(414041/500000)), ((820597/1000000),(1)), ((119813/1000000),(294019/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨33,9,true,(217749/500000)⟩, ⟨34,8,false,(14539/25000)⟩,
   ⟨35,10,true,(2867/6250)⟩, ⟨36,11,true,(294913/500000)⟩,
   ⟨37,10,true,(484361/1000000)⟩, ⟨37,11,true,(311329/500000)⟩,
   ⟨38,11,true,(355987/500000)⟩, ⟨39,3,false,(223253/250000)⟩]

def state5 : Box := [((119811/1000000),(8443/40000)), ((105659/1000000),(312377/1000000)), ((675149/1000000),(881867/1000000)), ((8517/12500),(223253/250000)), ((271441/1000000),(101461/250000)), ((14199/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((396559/1000000),(14539/25000)), ((217749/500000),(569507/1000000)), ((484361/1000000),(612527/1000000)), ((355987/500000),(414041/500000)), ((820597/1000000),(1)), ((119813/1000000),(294019/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨39,11,true,(362783/500000)⟩, ⟨40,9,false,(553959/1000000)⟩,
   ⟨41,1,true,(21139/200000)⟩, ⟨42,2,false,(881577/1000000)⟩,
   ⟨43,9,false,(546749/1000000)⟩, ⟨44,0,true,(119863/1000000)⟩,
   ⟨5,0,false,(151667/1000000)⟩, ⟨5,3,false,(383361/500000)⟩]

def state6 : Box := [((119863/1000000),(151667/1000000)), ((21139/200000),(312377/1000000)), ((675149/1000000),(881577/1000000)), ((8517/12500),(383361/500000)), ((271441/1000000),(101461/250000)), ((14199/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((396559/1000000),(14539/25000)), ((217749/500000),(546749/1000000)), ((484361/1000000),(612527/1000000)), ((362783/500000),(414041/500000)), ((820597/1000000),(1)), ((119813/1000000),(294019/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨5,4,false,(312707/1000000)⟩, ⟨6,5,true,(227197/250000)⟩,
   ⟨45,13,true,(119863/1000000)⟩, ⟨8,1,false,(312087/1000000)⟩,
   ⟨8,2,true,(135037/200000)⟩, ⟨11,1,false,(283367/1000000)⟩,
   ⟨12,2,false,(856229/1000000)⟩, ⟨12,12,true,(847259/1000000)⟩]

def state7 : Box := [((119863/1000000),(151667/1000000)), ((21139/200000),(283367/1000000)), ((135037/200000),(856229/1000000)), ((8517/12500),(383361/500000)), ((271441/1000000),(312707/1000000)), ((227197/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((396559/1000000),(14539/25000)), ((217749/500000),(546749/1000000)), ((484361/1000000),(612527/1000000)), ((362783/500000),(414041/500000)), ((847259/1000000),(1)), ((119863/1000000),(294019/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨14,3,true,(681377/1000000)⟩, ⟨16,4,true,(274049/1000000)⟩,
   ⟨16,5,false,(486713/500000)⟩, ⟨17,3,true,(693329/1000000)⟩,
   ⟨17,13,false,(88907/500000)⟩, ⟨20,8,false,(110413/200000)⟩,
   ⟨21,9,false,(496647/1000000)⟩, ⟨46,8,true,(204267/500000)⟩]

def state8 : Box := [((119863/1000000),(151667/1000000)), ((21139/200000),(283367/1000000)), ((135037/200000),(856229/1000000)), ((693329/1000000),(383361/500000)), ((274049/1000000),(312707/1000000)), ((227197/250000),(486713/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((204267/500000),(110413/200000)), ((217749/500000),(496647/1000000)), ((484361/1000000),(612527/1000000)), ((362783/500000),(414041/500000)), ((847259/1000000),(1)), ((119863/1000000),(88907/500000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨24,8,false,(263749/500000)⟩, ⟨26,10,false,(601797/1000000)⟩,
   ⟨47,11,false,(390987/500000)⟩, ⟨29,10,false,(299441/500000)⟩,
   ⟨30,10,true,(484409/1000000)⟩, ⟨31,10,false,(561149/1000000)⟩,
   ⟨48,8,true,(217769/500000)⟩, ⟨49,10,true,(501167/1000000)⟩]

def state9 : Box := [((119863/1000000),(151667/1000000)), ((21139/200000),(283367/1000000)), ((135037/200000),(856229/1000000)), ((693329/1000000),(383361/500000)), ((274049/1000000),(312707/1000000)), ((227197/250000),(486713/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((217769/500000),(263749/500000)), ((217749/500000),(496647/1000000)), ((501167/1000000),(561149/1000000)), ((362783/500000),(390987/500000)), ((847259/1000000),(1)), ((119863/1000000),(88907/500000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨33,8,false,(247429/500000)⟩, ⟨33,9,true,(462629/1000000)⟩,
   ⟨34,2,true,(714349/1000000)⟩, ⟨50,11,false,(776833/1000000)⟩,
   ⟨37,10,true,(525057/1000000)⟩, ⟨37,12,false,(1237/1250)⟩,
   ⟨38,3,false,(753549/1000000)⟩, ⟨38,11,true,(374297/500000)⟩]

def state10 : Box := [((119863/1000000),(151667/1000000)), ((21139/200000),(283367/1000000)), ((714349/1000000),(856229/1000000)), ((693329/1000000),(753549/1000000)), ((274049/1000000),(312707/1000000)), ((227197/250000),(486713/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((217769/500000),(247429/500000)), ((462629/1000000),(496647/1000000)), ((525057/1000000),(561149/1000000)), ((374297/500000),(776833/1000000)), ((847259/1000000),(1237/1250)), ((119863/1000000),(88907/500000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut :=
  [⟨39,3,false,(735429/1000000)⟩, ⟨39,11,true,(94341/125000)⟩,
   ⟨51,12,true,(427309/500000)⟩, ⟨43,9,false,(991/2000)⟩,
   ⟨44,0,true,(123911/1000000)⟩, ⟨44,1,false,(60761/250000)⟩,
   ⟨44,2,true,(4493/6250)⟩, ⟨52,1,true,(54737/500000)⟩]

def state11 : Box := [((123911/1000000),(151667/1000000)), ((54737/500000),(60761/250000)), ((4493/6250),(856229/1000000)), ((693329/1000000),(735429/1000000)), ((274049/1000000),(312707/1000000)), ((227197/250000),(486713/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((217769/500000),(247429/500000)), ((462629/1000000),(991/2000)), ((525057/1000000),(561149/1000000)), ((94341/125000),(776833/1000000)), ((427309/500000),(1237/1250)), ((119863/1000000),(88907/500000))]

theorem cuts11_checked : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut :=
  [⟨5,0,false,(72623/500000)⟩, ⟨5,4,false,(4707/15625)⟩,
   ⟨6,5,true,(228209/250000)⟩, ⟨45,13,true,(62269/500000)⟩,
   ⟨12,2,false,(208811/250000)⟩, ⟨12,12,true,(892941/1000000)⟩,
   ⟨14,2,false,(396129/500000)⟩, ⟨14,3,true,(22223/31250)⟩]

def state12 : Box := [((123911/1000000),(72623/500000)), ((54737/500000),(60761/250000)), ((4493/6250),(396129/500000)), ((22223/31250),(735429/1000000)), ((274049/1000000),(4707/15625)), ((228209/250000),(486713/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((217769/500000),(247429/500000)), ((462629/1000000),(991/2000)), ((525057/1000000),(561149/1000000)), ((94341/125000),(776833/1000000)), ((892941/1000000),(1237/1250)), ((62269/500000),(88907/500000))]

theorem cuts12_checked : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut :=
  [⟨16,4,true,(282739/1000000)⟩, ⟨16,5,false,(473623/500000)⟩,
   ⟨17,3,true,(14599/20000)⟩, ⟨17,4,false,(72053/250000)⟩,
   ⟨17,12,false,(905577/1000000)⟩, ⟨17,13,false,(129199/1000000)⟩,
   ⟨53,2,false,(79173/100000)⟩, ⟨20,8,false,(488607/1000000)⟩]

def state13 : Box := [((123911/1000000),(72623/500000)), ((54737/500000),(60761/250000)), ((4493/6250),(79173/100000)), ((14599/20000),(735429/1000000)), ((282739/1000000),(72053/250000)), ((228209/250000),(473623/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((217769/500000),(488607/1000000)), ((462629/1000000),(991/2000)), ((525057/1000000),(561149/1000000)), ((94341/125000),(776833/1000000)), ((892941/1000000),(905577/1000000)), ((62269/500000),(129199/1000000))]

theorem cuts13_checked : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut :=
  [⟨21,8,false,(466449/1000000)⟩, ⟨21,9,false,(474031/1000000)⟩,
   ⟨46,2,false,(189601/250000)⟩, ⟨46,8,true,(447449/1000000)⟩,
   ⟨25,1,false,(175701/1000000)⟩, ⟨47,10,false,(533049/1000000)⟩,
   ⟨47,11,false,(757699/1000000)⟩]

def state14 : Box := [((123911/1000000),(72623/500000)), ((54737/500000),(175701/1000000)), ((4493/6250),(189601/250000)), ((14599/20000),(735429/1000000)), ((282739/1000000),(72053/250000)), ((228209/250000),(473623/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((447449/1000000),(466449/1000000)), ((462629/1000000),(474031/1000000)), ((525057/1000000),(533049/1000000)), ((94341/125000),(757699/1000000)), ((892941/1000000),(905577/1000000)), ((62269/500000),(129199/1000000))]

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
  have h0 := factor27_nonneg S hbox hs
  have h1 := IntervalCertificate.Polynomial.le_of_corners (p := factor27)
    (by decide +kernel) state14.lower state14.upper phys (-242173517/250000000000) (fun i _ => hb i) (by decide +kernel)
  linarith only [h0,h1]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmpmStage0.Coordinates
