module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.LowerPlacement

/-! The coordinate refinements following CS_FH/rmppmppmpmLHmpmmm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-373193/1000000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(373193/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-22211/50000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(22211/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[2]), ((-1),[1]), ((-347/500),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1]), ((-347/500),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((296941/500000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(203059/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor6 : Polynomial := [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5]), ((-327223/1000000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(327223/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[2, 7]), ((-1),[1, 7]), ((-20731/100000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,6),true,(20731/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[2, 7]), ((1),[1, 7]), ((71561/200000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,6),false,(71561/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6]), ((-6391/20000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,6),true,(6391/20000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-183867/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(183867/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-195469/1000000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(195469/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[2, 9]), ((1),[1, 9]), ((71561/200000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),false,(71561/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-354547/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(354547/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11]), ((-279/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3]), ((60667/125000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,6),false,(60667/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[8, 11]), ((-1),[1, 11]), ((-1),[9, 10]), ((1),[1, 9]), ((-161693/500000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(161693/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hb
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

def factor20 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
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

def factor22 : Polynomial := [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5]), ((-223241/1000000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,6),true,(223241/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-1),[4, 7]), ((1),[1, 7]), ((1),[6]), ((-1),[1]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-325077/1000000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(325077/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor26 : Polynomial := [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11]), ((-347/500),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,8,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-354547/1000000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(354547/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2]), ((-325077/1000000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,6),true,(325077/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((907/1000),[]), ((-1),[6]), ((-1),[7])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hc := S.lower_coordinate_sum S.anchors.2.2.2.2.2.1.le S.anchors.2.2.1.le
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hc ⊢
  linarith only [hc]

def factor30 : Polynomial := [((1),[1, 3]), ((-1),[0, 1]), ((1),[0]), ((-279/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((1),[7]), ((-1),[1, 7]), ((-1),[3, 6]), ((1),[1, 3]), ((-93/1000),[])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-347/500),[])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((-1),[6, 11]), ((1),[7, 10]), ((-1),[2, 7]), ((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-449/1000),[])]

theorem factor37_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor37.eval phys := by
  unfold factor37
  have hc := S.domain.quad_checked hs (q := (2,9,8,6)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]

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
   factor37_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,13,false,(533807/1000000)⟩, ⟨1,1,false,(391809/1000000)⟩,
   ⟨2,1,false,(187577/1000000)⟩, ⟨2,2,true,(159939/200000)⟩,
   ⟨3,12,true,(431079/500000)⟩, ⟨3,13,false,(384373/1000000)⟩,
   ⟨4,4,false,(768731/1000000)⟩, ⟨5,12,true,(928701/1000000)⟩]

def state0 : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(187577/1000000)), ((159939/200000),(881577/1000000)), ((736291/1000000),(907/1000)), ((626817/1000000),(768731/1000000)), ((736291/1000000),(1)), ((135111/1000000),(74679/125000)), ((72063/500000),(75189/125000)), ((63143/125000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(283429/500000)), ((312209/500000),(437703/500000)), ((928701/1000000),(1)), ((119863/1000000),(384373/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,13,true,(39677/250000)⟩, ⟨7,7,true,(33399/125000)⟩,
   ⟨8,7,false,(73067/125000)⟩, ⟨9,7,false,(116863/200000)⟩,
   ⟨10,6,true,(208907/1000000)⟩, ⟨11,6,false,(553027/1000000)⟩,
   ⟨12,9,true,(251931/1000000)⟩, ⟨13,9,false,(73067/125000)⟩]

def state1 : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(187577/1000000)), ((159939/200000),(881577/1000000)), ((736291/1000000),(907/1000)), ((626817/1000000),(768731/1000000)), ((736291/1000000),(1)), ((208907/1000000),(553027/1000000)), ((33399/125000),(116863/200000)), ((63143/125000),(788577/1000000)), ((251931/1000000),(73067/125000)), ((679461/2000000),(283429/500000)), ((312209/500000),(437703/500000)), ((928701/1000000),(1)), ((39677/250000),(384373/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨14,9,false,(272799/500000)⟩, ⟨15,10,false,(530031/1000000)⟩,
   ⟨15,13,true,(225347/1000000)⟩, ⟨16,6,true,(10661/50000)⟩,
   ⟨17,8,true,(27123/50000)⟩, ⟨18,8,true,(54673/100000)⟩,
   ⟨19,11,true,(314903/500000)⟩, ⟨20,8,false,(190037/250000)⟩]

def state2 : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(187577/1000000)), ((159939/200000),(881577/1000000)), ((736291/1000000),(907/1000)), ((626817/1000000),(768731/1000000)), ((736291/1000000),(1)), ((10661/50000),(553027/1000000)), ((33399/125000),(116863/200000)), ((54673/100000),(190037/250000)), ((251931/1000000),(272799/500000)), ((679461/2000000),(530031/1000000)), ((314903/500000),(437703/500000)), ((928701/1000000),(1)), ((225347/1000000),(384373/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨21,9,true,(135267/500000)⟩, ⟨22,6,true,(33397/125000)⟩,
   ⟨23,7,false,(578073/1000000)⟩, ⟨24,6,true,(168967/500000)⟩,
   ⟨25,8,true,(571753/1000000)⟩, ⟨26,1,false,(40323/250000)⟩,
   ⟨26,10,false,(500109/1000000)⟩, ⟨26,11,true,(834993/1000000)⟩]

def state3 : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(40323/250000)), ((159939/200000),(881577/1000000)), ((736291/1000000),(907/1000)), ((626817/1000000),(768731/1000000)), ((736291/1000000),(1)), ((168967/500000),(553027/1000000)), ((33399/125000),(578073/1000000)), ((571753/1000000),(190037/250000)), ((135267/500000),(272799/500000)), ((679461/2000000),(500109/1000000)), ((834993/1000000),(437703/500000)), ((928701/1000000),(1)), ((225347/1000000),(384373/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨26,12,true,(191743/200000)⟩, ⟨26,13,false,(94943/250000)⟩,
   ⟨27,4,true,(41079/62500)⟩, ⟨27,10,false,(86561/200000)⟩,
   ⟨28,6,false,(526349/1000000)⟩, ⟨29,7,false,(284533/500000)⟩,
   ⟨30,0,true,(158229/1000000)⟩, ⟨31,1,true,(110481/1000000)⟩]

def state4 : Box := [((158229/1000000),(379167/1000000)), ((110481/1000000),(40323/250000)), ((159939/200000),(881577/1000000)), ((736291/1000000),(907/1000)), ((41079/62500),(768731/1000000)), ((736291/1000000),(1)), ((168967/500000),(526349/1000000)), ((33399/125000),(284533/500000)), ((571753/1000000),(190037/250000)), ((135267/500000),(272799/500000)), ((679461/2000000),(86561/200000)), ((834993/1000000),(437703/500000)), ((191743/200000),(1)), ((225347/1000000),(94943/250000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨2,2,true,(804481/1000000)⟩, ⟨3,13,false,(357581/1000000)⟩,
   ⟨4,3,false,(442041/500000)⟩, ⟨4,4,false,(767017/1000000)⟩,
   ⟨5,2,false,(858821/1000000)⟩, ⟨5,12,true,(959511/1000000)⟩,
   ⟨7,7,true,(138513/500000)⟩, ⟨8,7,false,(556299/1000000)⟩]

def state5 : Box := [((158229/1000000),(379167/1000000)), ((110481/1000000),(40323/250000)), ((804481/1000000),(858821/1000000)), ((736291/1000000),(442041/500000)), ((41079/62500),(767017/1000000)), ((736291/1000000),(1)), ((168967/500000),(526349/1000000)), ((138513/500000),(556299/1000000)), ((571753/1000000),(190037/250000)), ((135267/500000),(272799/500000)), ((679461/2000000),(86561/200000)), ((834993/1000000),(437703/500000)), ((959511/1000000),(1)), ((225347/1000000),(357581/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨11,7,false,(498227/1000000)⟩, ⟨14,9,false,(537759/1000000)⟩,
   ⟨15,13,true,(232041/1000000)⟩, ⟨32,5,true,(35983/40000)⟩,
   ⟨18,8,true,(308273/500000)⟩, ⟨18,9,true,(139879/500000)⟩,
   ⟨20,8,false,(740139/1000000)⟩, ⟨33,3,true,(394023/500000)⟩]

def state6 : Box := [((158229/1000000),(379167/1000000)), ((110481/1000000),(40323/250000)), ((804481/1000000),(858821/1000000)), ((394023/500000),(442041/500000)), ((41079/62500),(767017/1000000)), ((35983/40000),(1)), ((168967/500000),(526349/1000000)), ((138513/500000),(498227/1000000)), ((308273/500000),(740139/1000000)), ((139879/500000),(537759/1000000)), ((679461/2000000),(86561/200000)), ((834993/1000000),(437703/500000)), ((959511/1000000),(1)), ((232041/1000000),(357581/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨33,5,true,(475293/500000)⟩, ⟨33,11,false,(43381/50000)⟩,
   ⟨21,9,true,(296737/1000000)⟩, ⟨34,9,false,(12773/25000)⟩,
   ⟨24,6,true,(177477/500000)⟩, ⟨35,7,true,(18303/62500)⟩,
   ⟨26,1,false,(74569/500000)⟩, ⟨26,11,true,(839999/1000000)⟩]

def state7 : Box := [((158229/1000000),(379167/1000000)), ((110481/1000000),(74569/500000)), ((804481/1000000),(858821/1000000)), ((394023/500000),(442041/500000)), ((41079/62500),(767017/1000000)), ((475293/500000),(1)), ((177477/500000),(526349/1000000)), ((18303/62500),(498227/1000000)), ((308273/500000),(740139/1000000)), ((296737/1000000),(12773/25000)), ((679461/2000000),(86561/200000)), ((839999/1000000),(43381/50000)), ((959511/1000000),(1)), ((232041/1000000),(357581/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨26,12,true,(485841/500000)⟩, ⟨26,13,false,(169607/500000)⟩,
   ⟨27,4,true,(132587/200000)⟩, ⟨27,10,false,(427159/1000000)⟩,
   ⟨28,6,false,(25343/50000)⟩, ⟨30,0,true,(86471/500000)⟩,
   ⟨31,0,false,(376417/1000000)⟩, ⟨31,1,true,(56223/500000)⟩]

def state8 : Box := [((86471/500000),(376417/1000000)), ((56223/500000),(74569/500000)), ((804481/1000000),(858821/1000000)), ((394023/500000),(442041/500000)), ((132587/200000),(767017/1000000)), ((475293/500000),(1)), ((177477/500000),(25343/50000)), ((18303/62500),(498227/1000000)), ((308273/500000),(740139/1000000)), ((296737/1000000),(12773/25000)), ((679461/2000000),(427159/1000000)), ((839999/1000000),(43381/50000)), ((485841/500000),(1)), ((232041/1000000),(169607/500000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨2,2,true,(403223/500000)⟩, ⟨4,3,false,(874561/1000000)⟩,
   ⟨4,4,false,(72337/100000)⟩, ⟨5,2,false,(427629/500000)⟩,
   ⟨36,4,true,(685617/1000000)⟩, ⟨11,7,false,(119059/250000)⟩,
   ⟨15,13,true,(237979/1000000)⟩, ⟨18,8,true,(126657/200000)⟩]

def state9 : Box := [((86471/500000),(376417/1000000)), ((56223/500000),(74569/500000)), ((403223/500000),(427629/500000)), ((394023/500000),(874561/1000000)), ((685617/1000000),(72337/100000)), ((475293/500000),(1)), ((177477/500000),(25343/50000)), ((18303/62500),(119059/250000)), ((126657/200000),(740139/1000000)), ((296737/1000000),(12773/25000)), ((679461/2000000),(427159/1000000)), ((839999/1000000),(43381/50000)), ((485841/500000),(1)), ((237979/1000000),(169607/500000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨18,9,true,(79651/250000)⟩, ⟨20,8,false,(360119/500000)⟩,
   ⟨33,3,true,(802781/1000000)⟩, ⟨33,5,true,(963067/1000000)⟩,
   ⟨33,11,false,(172877/200000)⟩, ⟨34,9,false,(97707/200000)⟩,
   ⟨24,6,true,(373297/1000000)⟩, ⟨35,7,true,(320793/1000000)⟩]

def state10 : Box := [((86471/500000),(376417/1000000)), ((56223/500000),(74569/500000)), ((403223/500000),(427629/500000)), ((802781/1000000),(874561/1000000)), ((685617/1000000),(72337/100000)), ((963067/1000000),(1)), ((373297/1000000),(25343/50000)), ((320793/1000000),(119059/250000)), ((126657/200000),(360119/500000)), ((79651/250000),(97707/200000)), ((679461/2000000),(427159/1000000)), ((839999/1000000),(172877/200000)), ((485841/500000),(1)), ((237979/1000000),(169607/500000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut :=
  [⟨26,1,false,(142937/1000000)⟩, ⟨26,10,false,(104997/250000)⟩,
   ⟨26,11,true,(168573/200000)⟩, ⟨26,12,true,(61119/62500)⟩,
   ⟨26,13,false,(322013/1000000)⟩, ⟨27,10,false,(97387/250000)⟩,
   ⟨28,6,false,(487873/1000000)⟩, ⟨37,6,false,(120321/250000)⟩]

def state11 : Box := [((86471/500000),(376417/1000000)), ((56223/500000),(142937/1000000)), ((403223/500000),(427629/500000)), ((802781/1000000),(874561/1000000)), ((685617/1000000),(72337/100000)), ((963067/1000000),(1)), ((373297/1000000),(120321/250000)), ((320793/1000000),(119059/250000)), ((126657/200000),(360119/500000)), ((79651/250000),(97707/200000)), ((679461/2000000),(97387/250000)), ((168573/200000),(172877/200000)), ((61119/62500),(1)), ((237979/1000000),(322013/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmmStage0.Coordinates
