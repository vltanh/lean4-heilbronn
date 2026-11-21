module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhlhlStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following BC_FH/rpmpmmpLHLHLHLHL-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhlhlStage0.Coordinates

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

def factor3 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-347/500),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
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

def factor6 : Polynomial := [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5]), ((-3903/12500),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(3903/12500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((721/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[2, 7]), ((-1),[1, 7]), ((-231817/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,6),true,(231817/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[6, 13]), ((-1),[3, 6]), ((-1),[13]), ((-1),[7, 12]), ((1),[7]), ((1),[3, 12]), ((-194077/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,6,9),true,(194077/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((762779/1000000),[]), ((1),[3, 6])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,6),true,(237221/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6]), ((-23413/125000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,6),true,(23413/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[4, 7]), ((1),[5, 6]), ((-1),[4, 5]), ((-1),[6]), ((245273/500000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,6),false,(245273/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-100607/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(100607/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[5, 6]), ((1),[0, 6]), ((338541/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),false,(338541/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-1),[8, 11]), ((1),[2, 11]), ((1),[9, 10]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2]), ((-41817/100000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,6),true,(41817/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12]), ((-231709/1000000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,6,9),true,(231709/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((-1),[6, 9]), ((1),[0, 6]), ((1),[7, 8]), ((-1),[0, 8]), ((-61207/500000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,6,7),true,(61207/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6]), ((-208451/1000000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,6),true,(208451/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((1),[4, 7]), ((-1),[0, 4]), ((-1),[6]), ((1),[0, 6]), ((-27289/200000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,6),true,(27289/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor30 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 13]), ((1),[5, 12]), ((-449/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hc := S.domain.quad_checked hs (q := (2,9,5,6)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor31 : Polynomial := [((1),[6, 9]), ((-1),[5, 6]), ((-1),[7, 8]), ((1),[5, 8]), ((-93/1000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10]), ((-93/1000),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((1),[8, 11]), ((-1),[7, 8]), ((-1),[6, 11]), ((-1),[9, 10]), ((1),[6, 9]), ((1),[7, 10]), ((-93/1000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (6,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]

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
   factor33_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(127837/1000000)⟩, ⟨1,1,true,(106631/1000000)⟩,
   ⟨2,0,false,(33593/200000)⟩, ⟨2,2,true,(397861/500000)⟩,
   ⟨2,5,true,(14998/15625)⟩, ⟨3,4,true,(397861/500000)⟩,
   ⟨4,13,true,(799/6250)⟩, ⟨5,2,false,(834007/1000000)⟩]

def state0 : Box := [((127837/1000000),(33593/200000)), ((106631/1000000),(568129/2000000)), ((397861/500000),(834007/1000000)), ((1127541/2000000),(688103/1000000)), ((397861/500000),(834099/1000000)), ((14998/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((216177/500000),(635039/1000000)), ((51091/125000),(59283/100000)), ((845329/2000000),(310807/500000)), ((24339/31250),(444301/500000)), ((435597/500000),(1)), ((799/6250),(218679/800000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,3,true,(583101/1000000)⟩, ⟨5,12,true,(242207/250000)⟩,
   ⟨5,13,false,(116421/500000)⟩, ⟨6,13,true,(67839/500000)⟩,
   ⟨7,3,false,(336729/500000)⟩, ⟨8,7,true,(318703/1000000)⟩,
   ⟨9,6,false,(658043/1000000)⟩, ⟨10,6,false,(560541/1000000)⟩]

def state1 : Box := [((127837/1000000),(33593/200000)), ((106631/1000000),(568129/2000000)), ((397861/500000),(834007/1000000)), ((583101/1000000),(336729/500000)), ((397861/500000),(834099/1000000)), ((14998/15625),(1)), ((669548013/6355931000),(560541/1000000)), ((318703/1000000),(1)), ((216177/500000),(635039/1000000)), ((51091/125000),(59283/100000)), ((845329/2000000),(310807/500000)), ((24339/31250),(444301/500000)), ((242207/250000),(1)), ((67839/500000),(116421/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨11,7,false,(387721/500000)⟩, ⟨12,7,true,(69741/200000)⟩,
   ⟨13,6,true,(115353/1000000)⟩, ⟨14,6,false,(427501/1000000)⟩,
   ⟨15,7,false,(750179/1000000)⟩, ⟨16,11,false,(888503/1000000)⟩,
   ⟨17,8,false,(39477/62500)⟩, ⟨18,9,true,(52209/125000)⟩]

def state2 : Box := [((127837/1000000),(33593/200000)), ((106631/1000000),(568129/2000000)), ((397861/500000),(834007/1000000)), ((583101/1000000),(336729/500000)), ((397861/500000),(834099/1000000)), ((14998/15625),(1)), ((115353/1000000),(427501/1000000)), ((69741/200000),(750179/1000000)), ((216177/500000),(39477/62500)), ((52209/125000),(59283/100000)), ((845329/2000000),(310807/500000)), ((24339/31250),(888503/1000000)), ((242207/250000),(1)), ((67839/500000),(116421/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,10,false,(620837/1000000)⟩, ⟨20,10,true,(436257/1000000)⟩,
   ⟨20,11,true,(409479/500000)⟩, ⟨21,8,true,(97489/200000)⟩,
   ⟨22,9,false,(533053/1000000)⟩, ⟨23,6,false,(415907/1000000)⟩,
   ⟨24,6,true,(59819/500000)⟩, ⟨25,7,true,(90121/250000)⟩]

def state3 : Box := [((127837/1000000),(33593/200000)), ((106631/1000000),(568129/2000000)), ((397861/500000),(834007/1000000)), ((583101/1000000),(336729/500000)), ((397861/500000),(834099/1000000)), ((14998/15625),(1)), ((59819/500000),(415907/1000000)), ((90121/250000),(750179/1000000)), ((97489/200000),(39477/62500)), ((52209/125000),(533053/1000000)), ((436257/1000000),(620837/1000000)), ((409479/500000),(888503/1000000)), ((242207/250000),(1)), ((67839/500000),(116421/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨26,7,true,(18827/50000)⟩, ⟨27,7,true,(195377/500000)⟩,
   ⟨28,7,true,(208259/500000)⟩, ⟨29,4,false,(834007/1000000)⟩,
   ⟨30,6,false,(80969/200000)⟩, ⟨0,0,true,(7991/62500)⟩,
   ⟨0,1,false,(280321/1000000)⟩, ⟨2,0,false,(167873/1000000)⟩]

def state4 : Box := [((7991/62500),(167873/1000000)), ((106631/1000000),(280321/1000000)), ((397861/500000),(834007/1000000)), ((583101/1000000),(336729/500000)), ((397861/500000),(834007/1000000)), ((14998/15625),(1)), ((59819/500000),(80969/200000)), ((208259/500000),(750179/1000000)), ((97489/200000),(39477/62500)), ((52209/125000),(533053/1000000)), ((436257/1000000),(620837/1000000)), ((409479/500000),(888503/1000000)), ((242207/250000),(1)), ((67839/500000),(116421/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨2,2,true,(39787/50000)⟩, ⟨2,5,true,(959983/1000000)⟩,
   ⟨3,4,true,(39787/50000)⟩, ⟨5,2,false,(827067/1000000)⟩,
   ⟨5,3,true,(29549/50000)⟩, ⟨5,12,true,(121873/125000)⟩,
   ⟨5,13,false,(54539/250000)⟩, ⟨6,13,true,(135697/1000000)⟩]

def state5 : Box := [((7991/62500),(167873/1000000)), ((106631/1000000),(280321/1000000)), ((39787/50000),(827067/1000000)), ((29549/50000),(336729/500000)), ((39787/50000),(834007/1000000)), ((959983/1000000),(1)), ((59819/500000),(80969/200000)), ((208259/500000),(750179/1000000)), ((97489/200000),(39477/62500)), ((52209/125000),(533053/1000000)), ((436257/1000000),(620837/1000000)), ((409479/500000),(888503/1000000)), ((121873/125000),(1)), ((135697/1000000),(54539/250000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨7,3,false,(671031/1000000)⟩, ⟨15,6,false,(389579/1000000)⟩,
   ⟨15,7,false,(371451/500000)⟩, ⟨16,11,false,(888491/1000000)⟩,
   ⟨17,8,false,(625449/1000000)⟩, ⟨18,9,true,(446603/1000000)⟩,
   ⟨19,10,false,(620741/1000000)⟩, ⟨20,10,true,(222887/500000)⟩]

def state6 : Box := [((7991/62500),(167873/1000000)), ((106631/1000000),(280321/1000000)), ((39787/50000),(827067/1000000)), ((29549/50000),(671031/1000000)), ((39787/50000),(834007/1000000)), ((959983/1000000),(1)), ((59819/500000),(389579/1000000)), ((208259/500000),(371451/500000)), ((97489/200000),(625449/1000000)), ((446603/1000000),(533053/1000000)), ((222887/500000),(620741/1000000)), ((409479/500000),(888491/1000000)), ((121873/125000),(1)), ((135697/1000000),(54539/250000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨20,11,true,(823927/1000000)⟩, ⟨21,8,true,(507389/1000000)⟩,
   ⟨22,8,false,(588861/1000000)⟩, ⟨22,9,false,(510301/1000000)⟩,
   ⟨31,7,false,(742577/1000000)⟩, ⟨24,6,true,(120449/1000000)⟩,
   ⟨28,7,true,(208707/500000)⟩, ⟨29,4,false,(827067/1000000)⟩]

def state7 : Box := [((7991/62500),(167873/1000000)), ((106631/1000000),(280321/1000000)), ((39787/50000),(827067/1000000)), ((29549/50000),(671031/1000000)), ((39787/50000),(827067/1000000)), ((959983/1000000),(1)), ((120449/1000000),(389579/1000000)), ((208707/500000),(742577/1000000)), ((507389/1000000),(588861/1000000)), ((446603/1000000),(510301/1000000)), ((222887/500000),(620741/1000000)), ((823927/1000000),(888491/1000000)), ((121873/125000),(1)), ((135697/1000000),(54539/250000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨0,0,true,(2017/15625)⟩, ⟨0,1,false,(273077/1000000)⟩,
   ⟨1,1,true,(3337/31250)⟩, ⟨2,0,false,(160891/1000000)⟩,
   ⟨2,2,true,(159373/200000)⟩, ⟨2,5,true,(968197/1000000)⟩,
   ⟨3,4,true,(159373/200000)⟩, ⟨5,2,false,(826277/1000000)⟩]

def state8 : Box := [((2017/15625),(160891/1000000)), ((3337/31250),(273077/1000000)), ((159373/200000),(826277/1000000)), ((29549/50000),(671031/1000000)), ((159373/200000),(827067/1000000)), ((968197/1000000),(1)), ((120449/1000000),(389579/1000000)), ((208707/500000),(742577/1000000)), ((507389/1000000),(588861/1000000)), ((446603/1000000),(510301/1000000)), ((222887/500000),(620741/1000000)), ((823927/1000000),(888491/1000000)), ((121873/125000),(1)), ((135697/1000000),(54539/250000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨5,3,true,(7419/12500)⟩, ⟨5,12,true,(195307/200000)⟩,
   ⟨5,13,false,(26651/125000)⟩, ⟨6,13,true,(136917/1000000)⟩,
   ⟨7,3,false,(167257/250000)⟩, ⟨15,6,false,(194189/500000)⟩,
   ⟨15,7,false,(370837/500000)⟩, ⟨16,11,false,(177511/200000)⟩]

def state9 : Box := [((2017/15625),(160891/1000000)), ((3337/31250),(273077/1000000)), ((159373/200000),(826277/1000000)), ((7419/12500),(167257/250000)), ((159373/200000),(827067/1000000)), ((968197/1000000),(1)), ((120449/1000000),(194189/500000)), ((208707/500000),(370837/500000)), ((507389/1000000),(588861/1000000)), ((446603/1000000),(510301/1000000)), ((222887/500000),(620741/1000000)), ((823927/1000000),(177511/200000)), ((195307/200000),(1)), ((136917/1000000),(26651/125000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨32,10,false,(610613/1000000)⟩, ⟨18,9,true,(91547/200000)⟩,
   ⟨20,10,true,(115861/250000)⟩, ⟨20,11,true,(416207/500000)⟩,
   ⟨21,1,false,(241779/1000000)⟩, ⟨21,8,true,(257829/500000)⟩,
   ⟨22,8,false,(571009/1000000)⟩, ⟨22,9,false,(100257/200000)⟩]

def state10 : Box := [((2017/15625),(160891/1000000)), ((3337/31250),(241779/1000000)), ((159373/200000),(826277/1000000)), ((7419/12500),(167257/250000)), ((159373/200000),(827067/1000000)), ((968197/1000000),(1)), ((120449/1000000),(194189/500000)), ((208707/500000),(370837/500000)), ((257829/500000),(571009/1000000)), ((91547/200000),(100257/200000)), ((115861/250000),(610613/1000000)), ((416207/500000),(177511/200000)), ((195307/200000),(1)), ((136917/1000000),(26651/125000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut :=
  [⟨31,7,false,(182983/250000)⟩, ⟨24,6,true,(973/8000)⟩,
   ⟨33,6,false,(75981/200000)⟩, ⟨28,7,true,(84427/200000)⟩,
   ⟨29,4,false,(826277/1000000)⟩]

def state11 : Box := [((2017/15625),(160891/1000000)), ((3337/31250),(241779/1000000)), ((159373/200000),(826277/1000000)), ((7419/12500),(167257/250000)), ((159373/200000),(826277/1000000)), ((968197/1000000),(1)), ((973/8000),(75981/200000)), ((84427/200000),(182983/250000)), ((257829/500000),(571009/1000000)), ((91547/200000),(100257/200000)), ((115861/250000),(610613/1000000)), ((416207/500000),(177511/200000)), ((195307/200000),(1)), ((136917/1000000),(26651/125000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhlhlStage0.Coordinates
