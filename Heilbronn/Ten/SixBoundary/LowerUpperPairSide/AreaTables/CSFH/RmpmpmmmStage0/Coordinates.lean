module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmmmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_FH/rmpmpmmm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmmmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-148701/1000000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(148701/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-95479/500000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(95479/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[5]), ((-1),[0]), ((-60811/250000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(60811/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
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

def factor4 : Polynomial := [((36733/125000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(88267/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2]), ((-347/500),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12]), ((-179497/500000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,9),true,(179497/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((647337/1000000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(352663/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((394569/500000),[]), ((1),[3, 8])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(105431/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-72553/250000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(72553/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-793/5000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(793/5000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-20209/200000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(20209/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-110557/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(110557/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12]), ((-7779/50000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(7779/50000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-240269/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(240269/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((-168777/500000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(168777/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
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

def factor19 : Polynomial := [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9]), ((-25931/200000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(25931/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((72481/250000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),false,(72481/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor22 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor23 : Polynomial := [((-107331/250000),[13]), ((-136065241/100000000),[2, 13]), ((107331/250000),[3, 12]), ((136065241/100000000),[2, 3]), ((178997641/100000000),[1, 13]), ((-178997641/100000000),[1, 3])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 0) (d := 1) (e := 2) (by decide +kernel)
      have he0 := exported_hold S hbox hs (⟨areaIndex (0,3,9),true,(148701/1000000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((241/625) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := exported_hold S hbox hs (⟨areaIndex (0,1,3),true,(419237/1000000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((3237/5000) : ℝ)^2 ≤ sarea (W 3) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := exported_hold S hbox hs (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((3049/10000) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (241/625)) (v := (3237/5000))
        (w := (3049/10000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  have hb := exported_hold S hbox hs (⟨areaIndex (1,2,9),false,(107331/250000)⟩ : Endpoint)
    (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  have hp : 0 ≤ sgArea false (Bracket.eval W (2,3,9)) := by
    rw [signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)]
    exact (S.domain.area_vars (areaIndex (2,3,9))).1
  have hm := mul_le_mul_of_nonneg_right hb hp
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc hm ⊢
  nlinarith only [hc,hm]

def factor24 : Polynomial := [((1),[1, 3]), ((-1),[0, 1]), ((1),[0]), ((-419237/1000000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(419237/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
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

def factor26 : Polynomial := [((1),[2, 3]), ((-1),[0, 2]), ((1),[0]), ((-43181/100000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(43181/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor27 : Polynomial := [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4]), ((522093/1000000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),false,(522093/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor28 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor29 : Polynomial := [((-1),[2]), ((1),[1]), ((430317/1000000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(430317/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor30 : Polynomial := [((36733/125000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(88267/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor31 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((647337/1000000),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(647337/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((907/1000),[]), ((1),[3, 12])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12]), ((-108643/1000000),[])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(108643/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor34 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor34_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor34.eval phys := by
  unfold factor34
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor35 : Polynomial := [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11]), ((-100013/250000),[])]

theorem factor35_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor35.eval phys := by
  unfold factor35
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,8,9),true,(100013/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor36 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((832929/1000000),[]), ((1),[3, 10])]

theorem factor36_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor36.eval phys := by
  unfold factor36
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(167071/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor37 : Polynomial := [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5]), ((154049/500000),[])]

theorem factor37_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor37.eval phys := by
  unfold factor37
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(154049/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor38 : Polynomial := [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10]), ((-158831/1000000),[])]

theorem factor38_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor38.eval phys := by
  unfold factor38
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(158831/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor39 : Polynomial := [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10]), ((-93/1000),[])]

theorem factor39_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor39.eval phys := by
  unfold factor39
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor40 : Polynomial := [((1),[8, 11]), ((-1),[5, 8]), ((-1),[9, 10]), ((1),[5, 10]), ((-52177/500000),[])]

theorem factor40_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor40.eval phys := by
  unfold factor40
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(52177/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor41 : Polynomial := [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8]), ((-93/1000),[])]

theorem factor41_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor41.eval phys := by
  unfold factor41
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor42 : Polynomial := [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3]), ((-93/1000),[])]

theorem factor42_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor42.eval phys := by
  unfold factor42
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor43 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor43_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor43.eval phys := by
  unfold factor43
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]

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
   factor43_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,13,false,(758299/1000000)⟩, ⟨1,0,false,(404521/500000)⟩,
   ⟨2,0,false,(189189/250000)⟩, ⟨3,12,true,(159939/200000)⟩,
   ⟨4,4,false,(558063/1000000)⟩, ⟨5,4,false,(71241/250000)⟩,
   ⟨5,12,true,(864061/1000000)⟩, ⟨5,13,true,(61959/250000)⟩]

def state0 : Box := [((119863/1000000),(189189/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(71241/250000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(907/1000)), ((4883/20000),(907/1000)), ((864061/1000000),(1)), ((61959/250000),(758299/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,5,false,(797697/1000000)⟩, ⟨7,5,false,(369773/500000)⟩,
   ⟨8,8,false,(858913/1000000)⟩, ⟨9,9,false,(749229/1000000)⟩,
   ⟨10,8,true,(352433/1000000)⟩, ⟨11,0,false,(110979/200000)⟩,
   ⟨12,10,false,(211677/250000)⟩, ⟨13,10,true,(22301/125000)⟩]

def state1 : Box := [((119863/1000000),(110979/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(71241/250000)), ((83193/200000),(369773/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((352433/1000000),(858913/1000000)), ((119863/1000000),(749229/1000000)), ((22301/125000),(211677/250000)), ((4883/20000),(907/1000)), ((864061/1000000),(1)), ((61959/250000),(758299/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨14,11,false,(447253/500000)⟩, ⟨15,11,true,(206479/500000)⟩,
   ⟨16,8,true,(51003/100000)⟩, ⟨17,10,true,(56697/250000)⟩,
   ⟨18,11,true,(101793/200000)⟩, ⟨19,9,true,(42133/250000)⟩,
   ⟨20,10,false,(362301/500000)⟩, ⟨21,3,false,(369773/500000)⟩]

def state2 : Box := [((119863/1000000),(110979/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(369773/500000)), ((21139/200000),(71241/250000)), ((83193/200000),(369773/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((51003/100000),(858913/1000000)), ((42133/250000),(749229/1000000)), ((56697/250000),(362301/500000)), ((101793/200000),(447253/500000)), ((864061/1000000),(1)), ((61959/250000),(758299/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨22,1,false,(71241/250000)⟩, ⟨23,13,false,(369773/500000)⟩,
   ⟨24,0,true,(291583/1000000)⟩, ⟨25,0,false,(413189/1000000)⟩,
   ⟨25,1,true,(103803/500000)⟩, ⟨25,5,true,(30897/50000)⟩,
   ⟨26,3,true,(434311/1000000)⟩, ⟨27,2,false,(81529/100000)⟩]

def state3 : Box := [((291583/1000000),(413189/1000000)), ((103803/500000),(71241/250000)), ((93/250),(81529/100000)), ((434311/1000000),(369773/500000)), ((21139/200000),(71241/250000)), ((30897/50000),(369773/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((51003/100000),(858913/1000000)), ((42133/250000),(749229/1000000)), ((56697/250000),(362301/500000)), ((101793/200000),(447253/500000)), ((864061/1000000),(1)), ((61959/250000),(369773/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨0,13,false,(118169/200000)⟩, ⟨28,4,true,(103803/500000)⟩,
   ⟨29,2,false,(715281/1000000)⟩, ⟨3,12,true,(450803/500000)⟩,
   ⟨5,2,false,(448087/1000000)⟩, ⟨5,4,false,(32537/125000)⟩,
   ⟨5,12,true,(242217/250000)⟩, ⟨5,13,true,(200737/500000)⟩]

def state4 : Box := [((291583/1000000),(413189/1000000)), ((103803/500000),(71241/250000)), ((93/250),(448087/1000000)), ((434311/1000000),(369773/500000)), ((103803/500000),(32537/125000)), ((30897/50000),(369773/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((51003/100000),(858913/1000000)), ((42133/250000),(749229/1000000)), ((56697/250000),(362301/500000)), ((101793/200000),(447253/500000)), ((242217/250000),(1)), ((200737/500000),(118169/200000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨30,3,true,(475297/1000000)⟩, ⟨31,3,false,(139393/200000)⟩,
   ⟨32,3,true,(249581/500000)⟩, ⟨33,3,true,(62843/125000)⟩,
   ⟨33,13,false,(36853/62500)⟩, ⟨6,5,false,(45331/62500)⟩,
   ⟨7,5,false,(698219/1000000)⟩, ⟨34,9,true,(96681/250000)⟩]

def state5 : Box := [((291583/1000000),(413189/1000000)), ((103803/500000),(71241/250000)), ((93/250),(448087/1000000)), ((62843/125000),(139393/200000)), ((103803/500000),(32537/125000)), ((30897/50000),(698219/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((51003/100000),(858913/1000000)), ((96681/250000),(749229/1000000)), ((56697/250000),(362301/500000)), ((101793/200000),(447253/500000)), ((242217/250000),(1)), ((200737/500000),(36853/62500))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨8,3,true,(145141/250000)⟩, ⟨8,8,false,(86347/125000)⟩,
   ⟨8,13,false,(510479/1000000)⟩, ⟨9,9,false,(618237/1000000)⟩,
   ⟨10,5,false,(174167/250000)⟩, ⟨10,8,true,(602071/1000000)⟩,
   ⟨10,9,false,(129231/250000)⟩, ⟨35,11,true,(518987/1000000)⟩]

def state6 : Box := [((291583/1000000),(413189/1000000)), ((103803/500000),(71241/250000)), ((93/250),(448087/1000000)), ((145141/250000),(139393/200000)), ((103803/500000),(32537/125000)), ((30897/50000),(174167/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((602071/1000000),(86347/125000)), ((96681/250000),(129231/250000)), ((56697/250000),(362301/500000)), ((518987/1000000),(447253/500000)), ((242217/250000),(1)), ((200737/500000),(510479/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨12,10,false,(678857/1000000)⟩, ⟨36,11,false,(793139/1000000)⟩,
   ⟨13,10,true,(136461/500000)⟩, ⟨37,10,false,(570343/1000000)⟩,
   ⟨38,11,true,(559103/1000000)⟩, ⟨39,10,false,(230337/500000)⟩,
   ⟨39,11,false,(384897/500000)⟩, ⟨40,11,true,(12287/20000)⟩]

def state7 : Box := [((291583/1000000),(413189/1000000)), ((103803/500000),(71241/250000)), ((93/250),(448087/1000000)), ((145141/250000),(139393/200000)), ((103803/500000),(32537/125000)), ((30897/50000),(174167/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((602071/1000000),(86347/125000)), ((96681/250000),(129231/250000)), ((136461/500000),(230337/500000)), ((12287/20000),(384897/500000)), ((242217/250000),(1)), ((200737/500000),(510479/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨41,9,false,(103243/200000)⟩, ⟨42,9,true,(193767/500000)⟩,
   ⟨16,8,true,(624691/1000000)⟩, ⟨17,10,true,(6769/20000)⟩,
   ⟨18,11,true,(693721/1000000)⟩, ⟨21,3,false,(174167/250000)⟩,
   ⟨22,1,false,(32537/125000)⟩, ⟨43,0,true,(96681/250000)⟩]

def state8 : Box := [((96681/250000),(413189/1000000)), ((103803/500000),(32537/125000)), ((93/250),(448087/1000000)), ((145141/250000),(174167/250000)), ((103803/500000),(32537/125000)), ((30897/50000),(174167/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((624691/1000000),(86347/125000)), ((193767/500000),(103243/200000)), ((6769/20000),(230337/500000)), ((693721/1000000),(384897/500000)), ((242217/250000),(1)), ((200737/500000),(510479/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨43,1,false,(223009/1000000)⟩, ⟨43,2,true,(108171/250000)⟩]

def state9 : Box := [((96681/250000),(413189/1000000)), ((103803/500000),(223009/1000000)), ((108171/250000),(448087/1000000)), ((145141/250000),(174167/250000)), ((103803/500000),(32537/125000)), ((30897/50000),(174167/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((624691/1000000),(86347/125000)), ((193767/500000),(103243/200000)), ((6769/20000),(230337/500000)), ((693721/1000000),(384897/500000)), ((242217/250000),(1)), ((200737/500000),(510479/1000000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state9.Holds phys := by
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
  exact refineBox_sound h8 hf cuts9_checked

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hb := refined S hbox hs
  have h0 := factor25_nonneg S hbox hs
  have h1 := IntervalCertificate.Polynomial.le_of_corners (p := factor25)
    (by decide +kernel) state9.lower state9.upper phys (-2984962313/125000000000) (fun i _ => hb i) (by decide +kernel)
  linarith only [h0,h1]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmmmStage0.Coordinates
