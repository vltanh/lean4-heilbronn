module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_EF/rmpmpmpmm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 3]), ((-1),[0, 1]), ((1),[0]), ((-21541/50000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(21541/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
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

def factor2 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-238449/500000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(238449/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[5]), ((-1),[0]), ((-382947/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(382947/1000000)⟩ : Endpoint) (by decide +kernel)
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

def factor6 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2]), ((-5132/15625),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(5132/15625)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((30311/100000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(69689/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12]), ((-353451/500000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(353451/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12]), ((-12697/40000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(12697/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-243531/1000000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(243531/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((353761/500000),[]), ((1),[3, 8])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(146239/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-203691/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(203691/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((907/1000),[]), ((1),[3, 10])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[4, 11]), ((1),[3, 4]), ((1),[11]), ((1),[10]), ((-174543/250000),[]), ((-1),[3, 10])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),false,(75457/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3]), ((-188113/1000000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(188113/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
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

def factor21 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-140367/1000000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(140367/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-10029/31250),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(10029/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-309479/1000000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(309479/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-3707/12500),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(3707/12500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor26 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor27 : Polynomial := [((551/1000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[4, 5])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hc := S.domain.quad_checked hs (q := (0,3,4,5)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor28 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-335707/1000000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(335707/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12]), ((-93/1000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((-1),[5, 12]), ((1),[4, 5]), ((-1),[10, 13]), ((1),[10]), ((1),[11, 12]), ((-1),[4, 11]), ((-449/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hc := S.domain.quad_checked hs (q := (4,5,9,8)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor31 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((551/1000),[]), ((-1),[9]), ((-1),[5, 8]), ((1),[3, 8])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hc := S.domain.quad_checked hs (q := (3,4,5,7)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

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
  [⟨0,0,true,(227487/1000000)⟩, ⟨1,1,true,(60193/500000)⟩,
   ⟨2,3,true,(577319/1000000)⟩, ⟨2,13,false,(215051/500000)⟩,
   ⟨3,0,false,(617053/1000000)⟩, ⟨3,5,true,(305217/500000)⟩,
   ⟨4,4,true,(60193/500000)⟩, ⟨5,13,true,(122133/1000000)⟩]

def state0 : Box := [((227487/1000000),(617053/1000000)), ((60193/500000),(299233/1000000)), ((93/250),(881847/1000000)), ((577319/1000000),(907/1000)), ((60193/500000),(299233/1000000)), ((305217/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((145031/500000),(733481/1000000)), ((183973/1000000),(329017/500000)), ((216207/500000),(907/1000)), ((171639/500000),(86201/100000)), ((278773/500000),(1)), ((122133/1000000),(215051/500000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,2,false,(881509/1000000)⟩, ⟨6,12,true,(559099/1000000)⟩,
   ⟨7,12,true,(148057/250000)⟩, ⟨8,4,false,(296047/1000000)⟩,
   ⟨9,3,true,(355659/500000)⟩, ⟨9,13,false,(238021/1000000)⟩,
   ⟨10,5,false,(918269/1000000)⟩, ⟨11,8,false,(689717/1000000)⟩]

def state1 : Box := [((227487/1000000),(617053/1000000)), ((60193/500000),(299233/1000000)), ((93/250),(881509/1000000)), ((355659/500000),(907/1000)), ((60193/500000),(296047/1000000)), ((305217/500000),(918269/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((145031/500000),(689717/1000000)), ((183973/1000000),(329017/500000)), ((216207/500000),(907/1000)), ((171639/500000),(86201/100000)), ((148057/250000),(1)), ((122133/1000000),(238021/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨12,9,false,(324777/500000)⟩, ⟨13,10,false,(758577/1000000)⟩,
   ⟨14,11,false,(430641/500000)⟩, ⟨15,11,true,(9539/25000)⟩,
   ⟨16,9,true,(92633/500000)⟩, ⟨17,8,false,(84337/125000)⟩,
   ⟨17,9,true,(32071/125000)⟩, ⟨18,11,true,(264851/500000)⟩]

def state2 : Box := [((227487/1000000),(617053/1000000)), ((60193/500000),(299233/1000000)), ((93/250),(881509/1000000)), ((355659/500000),(907/1000)), ((60193/500000),(296047/1000000)), ((305217/500000),(918269/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((145031/500000),(84337/125000)), ((32071/125000),(324777/500000)), ((216207/500000),(758577/1000000)), ((264851/500000),(430641/500000)), ((148057/250000),(1)), ((122133/1000000),(238021/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,8,true,(301563/1000000)⟩, ⟨20,11,false,(820397/1000000)⟩,
   ⟨21,9,true,(29023/100000)⟩, ⟨22,10,true,(220657/500000)⟩,
   ⟨23,9,false,(37837/62500)⟩, ⟨24,10,true,(57767/125000)⟩,
   ⟨25,5,true,(355659/500000)⟩, ⟨26,1,false,(296047/1000000)⟩]

def state3 : Box := [((227487/1000000),(617053/1000000)), ((60193/500000),(296047/1000000)), ((93/250),(881509/1000000)), ((355659/500000),(907/1000)), ((60193/500000),(296047/1000000)), ((355659/500000),(918269/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((301563/1000000),(84337/125000)), ((29023/100000),(37837/62500)), ((57767/125000),(758577/1000000)), ((264851/500000),(820397/1000000)), ((148057/250000),(1)), ((122133/1000000),(238021/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨27,0,false,(153067/250000)⟩, ⟨0,0,true,(115281/500000)⟩,
   ⟨1,0,false,(60413/100000)⟩, ⟨1,1,true,(2113/15625)⟩,
   ⟨3,0,false,(267661/500000)⟩, ⟨4,4,true,(2113/15625)⟩,
   ⟨5,2,true,(525953/1000000)⟩, ⟨5,13,true,(62309/500000)⟩]

def state4 : Box := [((115281/500000),(267661/500000)), ((2113/15625),(296047/1000000)), ((525953/1000000),(881509/1000000)), ((355659/500000),(907/1000)), ((2113/15625),(296047/1000000)), ((355659/500000),(918269/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((301563/1000000),(84337/125000)), ((29023/100000),(37837/62500)), ((57767/125000),(758577/1000000)), ((264851/500000),(820397/1000000)), ((148057/250000),(1)), ((62309/500000),(238021/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨6,2,false,(881133/1000000)⟩, ⟨6,12,true,(34681/50000)⟩,
   ⟨7,2,false,(209771/250000)⟩, ⟨7,12,true,(761401/1000000)⟩,
   ⟨8,4,false,(280261/1000000)⟩, ⟨9,3,true,(160867/200000)⟩,
   ⟨9,13,false,(202787/1000000)⟩, ⟨10,5,false,(2812/3125)⟩]

def state5 : Box := [((115281/500000),(267661/500000)), ((2113/15625),(296047/1000000)), ((525953/1000000),(209771/250000)), ((160867/200000),(907/1000)), ((2113/15625),(280261/1000000)), ((355659/500000),(2812/3125)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((301563/1000000),(84337/125000)), ((29023/100000),(37837/62500)), ((57767/125000),(758577/1000000)), ((264851/500000),(820397/1000000)), ((761401/1000000),(1)), ((62309/500000),(202787/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨28,10,true,(234729/500000)⟩, ⟨13,10,false,(739653/1000000)⟩,
   ⟨16,8,false,(13009/20000)⟩, ⟨17,8,false,(148003/250000)⟩,
   ⟨18,11,true,(148231/250000)⟩, ⟨19,8,true,(382413/1000000)⟩,
   ⟨20,11,false,(101517/125000)⟩, ⟨21,9,true,(19263/62500)⟩]

def state6 : Box := [((115281/500000),(267661/500000)), ((2113/15625),(296047/1000000)), ((525953/1000000),(209771/250000)), ((160867/200000),(907/1000)), ((2113/15625),(280261/1000000)), ((355659/500000),(2812/3125)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((382413/1000000),(148003/250000)), ((19263/62500),(37837/62500)), ((234729/500000),(739653/1000000)), ((148231/250000),(101517/125000)), ((761401/1000000),(1)), ((62309/500000),(202787/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨29,9,true,(94321/250000)⟩, ⟨23,9,false,(2973/5000)⟩,
   ⟨24,10,true,(252597/500000)⟩, ⟨25,3,false,(2812/3125)⟩,
   ⟨25,5,true,(160867/200000)⟩, ⟨26,1,false,(280261/1000000)⟩,
   ⟨30,10,true,(126303/250000)⟩, ⟨0,0,true,(248187/1000000)⟩]

def state7 : Box := [((248187/1000000),(267661/500000)), ((2113/15625),(280261/1000000)), ((525953/1000000),(209771/250000)), ((160867/200000),(2812/3125)), ((2113/15625),(280261/1000000)), ((160867/200000),(2812/3125)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((382413/1000000),(148003/250000)), ((94321/250000),(2973/5000)), ((126303/250000),(739653/1000000)), ((148231/250000),(101517/125000)), ((761401/1000000),(1)), ((62309/500000),(202787/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨1,1,true,(142713/1000000)⟩, ⟨3,0,false,(516893/1000000)⟩,
   ⟨4,4,true,(142713/1000000)⟩, ⟨5,2,true,(300661/500000)⟩,
   ⟨5,13,true,(133549/1000000)⟩, ⟨6,12,true,(763843/1000000)⟩,
   ⟨7,2,false,(806073/1000000)⟩, ⟨7,12,true,(83677/100000)⟩]

def state8 : Box := [((248187/1000000),(516893/1000000)), ((142713/1000000),(280261/1000000)), ((300661/500000),(806073/1000000)), ((160867/200000),(2812/3125)), ((142713/1000000),(280261/1000000)), ((160867/200000),(2812/3125)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((382413/1000000),(148003/250000)), ((94321/250000),(2973/5000)), ((126303/250000),(739653/1000000)), ((148231/250000),(101517/125000)), ((83677/100000),(1)), ((133549/1000000),(202787/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨8,4,false,(269917/1000000)⟩, ⟨9,3,true,(165773/200000)⟩,
   ⟨9,13,false,(96469/500000)⟩, ⟨10,4,true,(90759/500000)⟩,
   ⟨10,5,false,(442777/500000)⟩, ⟨13,10,false,(367093/500000)⟩,
   ⟨16,8,false,(579009/1000000)⟩, ⟨16,10,true,(107629/200000)⟩]

def state9 : Box := [((248187/1000000),(516893/1000000)), ((142713/1000000),(280261/1000000)), ((300661/500000),(806073/1000000)), ((165773/200000),(2812/3125)), ((90759/500000),(269917/1000000)), ((160867/200000),(442777/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((382413/1000000),(579009/1000000)), ((94321/250000),(2973/5000)), ((107629/200000),(367093/500000)), ((148231/250000),(101517/125000)), ((83677/100000),(1)), ((133549/1000000),(96469/500000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨17,8,false,(284813/500000)⟩, ⟨17,9,true,(189501/500000)⟩,
   ⟨18,11,true,(26147/40000)⟩, ⟨19,8,true,(222353/500000)⟩,
   ⟨20,11,false,(803043/1000000)⟩, ⟨29,9,true,(458843/1000000)⟩,
   ⟨23,9,false,(584213/1000000)⟩, ⟨24,10,true,(560761/1000000)⟩]

def state10 : Box := [((248187/1000000),(516893/1000000)), ((142713/1000000),(280261/1000000)), ((300661/500000),(806073/1000000)), ((165773/200000),(2812/3125)), ((90759/500000),(269917/1000000)), ((160867/200000),(442777/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((222353/500000),(284813/500000)), ((458843/1000000),(584213/1000000)), ((560761/1000000),(367093/500000)), ((26147/40000),(803043/1000000)), ((83677/100000),(1)), ((133549/1000000),(96469/500000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut :=
  [⟨25,3,false,(442777/500000)⟩, ⟨25,5,true,(165773/200000)⟩,
   ⟨26,1,false,(269917/1000000)⟩, ⟨31,9,false,(286501/500000)⟩]

def state11 : Box := [((248187/1000000),(516893/1000000)), ((142713/1000000),(269917/1000000)), ((300661/500000),(806073/1000000)), ((165773/200000),(442777/500000)), ((90759/500000),(269917/1000000)), ((165773/200000),(442777/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((222353/500000),(284813/500000)), ((458843/1000000),(286501/500000)), ((560761/1000000),(367093/500000)), ((26147/40000),(803043/1000000)), ((83677/100000),(1)), ((133549/1000000),(96469/500000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmmStage0.Coordinates
