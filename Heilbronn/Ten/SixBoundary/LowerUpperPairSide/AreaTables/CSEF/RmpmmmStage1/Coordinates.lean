module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight

/-! The coordinate refinements following CS_EF/rmpmmm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage1.Coordinates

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

def factor2 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-168617/500000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(168617/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[5]), ((-1),[0]), ((-423699/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(423699/1000000)⟩ : Endpoint) (by decide +kernel)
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

def factor6 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-62361/200000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(62361/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[2]), ((1),[1]), ((57137/100000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(57137/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((153/500),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2]), ((153/500),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(153/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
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

def factor11 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((127297/200000),[]), ((1),[3, 8])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(72703/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11]), ((-279/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hb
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

def factor15 : Polynomial := [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5]), ((417183/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(417183/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-72703/200000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(72703/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[8, 11]), ((-1),[2, 11]), ((-1),[9, 10]), ((1),[2, 9]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[8, 11]), ((-1),[8]), ((-1),[4, 11]), ((-1),[9, 10]), ((1),[4, 9]), ((1),[10]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-161669/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(161669/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-52937/125000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(52937/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-23199/100000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(23199/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-297219/1000000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(297219/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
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

def factor27 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor28 : Polynomial := [((1),[2, 13]), ((-1),[13]), ((1),[3, 12]), ((-1),[1, 3]), ((-449/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hc := S.domain.quad_checked hs (q := (1,2,9,3)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor29 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]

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
   factor29_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(34817/250000)⟩, ⟨1,0,false,(172083/500000)⟩,
   ⟨1,1,true,(19049/125000)⟩, ⟨2,13,false,(206151/500000)⟩,
   ⟨3,0,false,(325837/1000000)⟩, ⟨4,4,true,(19049/125000)⟩,
   ⟨5,13,true,(140489/1000000)⟩, ⟨6,2,true,(568389/1000000)⟩]

def state0 : Box := [((34817/250000),(325837/1000000)), ((19049/125000),(11471/50000)), ((568389/1000000),(203591/250000)), ((317551/500000),(23423/31250)), ((19049/125000),(11471/50000)), ((312577/500000),(23423/31250)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19891/40000),(830847/1000000)), ((2763/12500),(250707/500000)), ((343781/1000000),(134867/200000)), ((705609/1000000),(212791/250000)), ((388817/500000),(1)), ((140489/1000000),(206151/500000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,2,false,(80079/100000)⟩, ⟨8,2,false,(382843/500000)⟩,
   ⟨8,4,false,(218321/1000000)⟩, ⟨9,5,true,(630747/1000000)⟩,
   ⟨10,5,false,(23281/31250)⟩, ⟨11,9,false,(234609/500000)⟩,
   ⟨12,8,false,(396183/500000)⟩, ⟨13,12,true,(6299/8000)⟩]

def state1 : Box := [((34817/250000),(325837/1000000)), ((19049/125000),(11471/50000)), ((568389/1000000),(382843/500000)), ((317551/500000),(23423/31250)), ((19049/125000),(218321/1000000)), ((630747/1000000),(23281/31250)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19891/40000),(396183/500000)), ((2763/12500),(234609/500000)), ((343781/1000000),(134867/200000)), ((705609/1000000),(212791/250000)), ((6299/8000),(1)), ((140489/1000000),(206151/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨14,11,false,(420413/500000)⟩, ⟨15,10,false,(600461/1000000)⟩,
   ⟨16,10,false,(283791/500000)⟩, ⟨17,8,true,(550829/1000000)⟩,
   ⟨18,10,true,(353199/1000000)⟩, ⟨19,10,true,(95069/250000)⟩,
   ⟨20,8,true,(35993/62500)⟩, ⟨21,10,true,(192191/500000)⟩]

def state2 : Box := [((34817/250000),(325837/1000000)), ((19049/125000),(11471/50000)), ((568389/1000000),(382843/500000)), ((317551/500000),(23423/31250)), ((19049/125000),(218321/1000000)), ((630747/1000000),(23281/31250)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35993/62500),(396183/500000)), ((2763/12500),(234609/500000)), ((192191/500000),(283791/500000)), ((705609/1000000),(420413/500000)), ((6299/8000),(1)), ((140489/1000000),(206151/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨22,9,false,(228103/500000)⟩, ⟨23,11,true,(36271/50000)⟩,
   ⟨24,9,true,(232971/1000000)⟩, ⟨25,9,false,(225687/500000)⟩,
   ⟨26,3,false,(23281/31250)⟩, ⟨26,5,true,(317551/500000)⟩,
   ⟨27,1,false,(218321/1000000)⟩, ⟨28,12,true,(799269/1000000)⟩]

def state3 : Box := [((34817/250000),(325837/1000000)), ((19049/125000),(218321/1000000)), ((568389/1000000),(382843/500000)), ((317551/500000),(23281/31250)), ((19049/125000),(218321/1000000)), ((317551/500000),(23281/31250)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35993/62500),(396183/500000)), ((232971/1000000),(225687/500000)), ((192191/500000),(283791/500000)), ((36271/50000),(420413/500000)), ((799269/1000000),(1)), ((140489/1000000),(206151/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨29,3,true,(639451/1000000)⟩, ⟨0,0,true,(3791/25000)⟩,
   ⟨1,0,false,(159507/500000)⟩, ⟨1,1,true,(2449/15625)⟩,
   ⟨2,13,false,(203879/500000)⟩, ⟨4,4,true,(2449/15625)⟩,
   ⟨5,13,true,(152721/1000000)⟩, ⟨6,2,true,(57527/100000)⟩]

def state4 : Box := [((3791/25000),(159507/500000)), ((2449/15625),(218321/1000000)), ((57527/100000),(382843/500000)), ((639451/1000000),(23281/31250)), ((2449/15625),(218321/1000000)), ((317551/500000),(23281/31250)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35993/62500),(396183/500000)), ((232971/1000000),(225687/500000)), ((192191/500000),(283791/500000)), ((36271/50000),(420413/500000)), ((799269/1000000),(1)), ((152721/1000000),(203879/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨8,2,false,(742067/1000000)⟩, ⟨8,3,true,(160841/250000)⟩,
   ⟨8,4,false,(21383/100000)⟩, ⟨9,5,true,(160841/250000)⟩,
   ⟨10,5,false,(742117/1000000)⟩, ⟨11,9,false,(221083/500000)⟩,
   ⟨12,8,false,(154957/200000)⟩, ⟨13,12,true,(162903/200000)⟩]

def state5 : Box := [((3791/25000),(159507/500000)), ((2449/15625),(218321/1000000)), ((57527/100000),(742067/1000000)), ((160841/250000),(23281/31250)), ((2449/15625),(21383/100000)), ((160841/250000),(742117/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35993/62500),(154957/200000)), ((232971/1000000),(221083/500000)), ((192191/500000),(283791/500000)), ((36271/50000),(420413/500000)), ((162903/200000),(1)), ((152721/1000000),(203879/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨14,11,false,(51649/62500)⟩, ⟨16,10,false,(279229/500000)⟩,
   ⟨17,8,true,(585671/1000000)⟩, ⟨19,10,true,(391069/1000000)⟩,
   ⟨22,9,false,(217869/500000)⟩, ⟨23,11,true,(184091/250000)⟩,
   ⟨24,9,true,(245273/1000000)⟩, ⟨26,3,false,(742117/1000000)⟩]

def state6 : Box := [((3791/25000),(159507/500000)), ((2449/15625),(218321/1000000)), ((57527/100000),(742067/1000000)), ((160841/250000),(742117/1000000)), ((2449/15625),(21383/100000)), ((160841/250000),(742117/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((585671/1000000),(154957/200000)), ((245273/1000000),(217869/500000)), ((391069/1000000),(279229/500000)), ((184091/250000),(51649/62500)), ((162903/200000),(1)), ((152721/1000000),(203879/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨27,1,false,(21383/100000)⟩, ⟨28,12,true,(407421/500000)⟩,
   ⟨0,0,true,(39721/250000)⟩, ⟨1,0,false,(307193/1000000)⟩,
   ⟨1,1,true,(31891/200000)⟩, ⟨2,13,false,(404883/1000000)⟩,
   ⟨4,4,true,(31891/200000)⟩, ⟨5,13,true,(1277/8000)⟩]

def state7 : Box := [((39721/250000),(307193/1000000)), ((31891/200000),(21383/100000)), ((57527/100000),(742067/1000000)), ((160841/250000),(742117/1000000)), ((31891/200000),(21383/100000)), ((160841/250000),(742117/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((585671/1000000),(154957/200000)), ((245273/1000000),(217869/500000)), ((391069/1000000),(279229/500000)), ((184091/250000),(51649/62500)), ((407421/500000),(1)), ((1277/8000),(404883/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨6,2,true,(579611/1000000)⟩, ⟨8,2,false,(727717/1000000)⟩,
   ⟨8,3,true,(162803/250000)⟩, ⟨8,4,false,(105461/500000)⟩,
   ⟨9,5,true,(162803/250000)⟩, ⟨10,5,false,(147931/200000)⟩,
   ⟨12,8,false,(95887/125000)⟩, ⟨13,12,true,(824851/1000000)⟩]

def state8 : Box := [((39721/250000),(307193/1000000)), ((31891/200000),(21383/100000)), ((579611/1000000),(727717/1000000)), ((162803/250000),(742117/1000000)), ((31891/200000),(105461/500000)), ((162803/250000),(147931/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((585671/1000000),(95887/125000)), ((245273/1000000),(217869/500000)), ((391069/1000000),(279229/500000)), ((184091/250000),(51649/62500)), ((824851/1000000),(1)), ((1277/8000),(404883/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨14,11,false,(823267/1000000)⟩, ⟨16,10,false,(111227/200000)⟩,
   ⟨17,8,true,(37049/62500)⟩, ⟨19,10,true,(395379/1000000)⟩,
   ⟨22,9,false,(106461/250000)⟩, ⟨23,11,true,(186053/250000)⟩,
   ⟨24,9,true,(252323/1000000)⟩, ⟨26,3,false,(147931/200000)⟩]

def state9 : Box := [((39721/250000),(307193/1000000)), ((31891/200000),(21383/100000)), ((579611/1000000),(727717/1000000)), ((162803/250000),(147931/200000)), ((31891/200000),(105461/500000)), ((162803/250000),(147931/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((37049/62500),(95887/125000)), ((252323/1000000),(106461/250000)), ((395379/1000000),(111227/200000)), ((186053/250000),(823267/1000000)), ((824851/1000000),(1)), ((1277/8000),(404883/1000000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨27,1,false,(105461/500000)⟩, ⟨28,12,true,(103157/125000)⟩]

def state10 : Box := [((39721/250000),(307193/1000000)), ((31891/200000),(105461/500000)), ((579611/1000000),(727717/1000000)), ((162803/250000),(147931/200000)), ((31891/200000),(105461/500000)), ((162803/250000),(147931/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((37049/62500),(95887/125000)), ((252323/1000000),(106461/250000)), ((395379/1000000),(111227/200000)), ((186053/250000),(823267/1000000)), ((103157/125000),(1)), ((1277/8000),(404883/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmmmStage1.Coordinates
