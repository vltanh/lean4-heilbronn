module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_FH/rpmppm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-53449/500000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(53449/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor1 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-470937/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(470937/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor2 : Polynomial := [((1),[5]), ((-1),[0]), ((-350259/500000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(350259/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor4 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor5 : Polynomial := [((1),[5]), ((-1),[2, 5]), ((1),[2, 3]), ((-708143/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(708143/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor6 : Polynomial := [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12]), ((-41229/125000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(41229/125000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor7 : Polynomial := [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8]), ((-197377/1000000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(197377/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor8 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-147897/500000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(147897/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor9 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-28061/125000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(28061/125000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor10 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-383377/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(383377/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor11 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-102083/1000000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(102083/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor12 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-34491/125000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(34491/125000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor13 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-4527/15625),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(4527/15625)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor14 : Polynomial := [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor15 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-156963/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(156963/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor16 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor17 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor18 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor19 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor20 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((551/1000),[]), ((-1),[13]), ((-1),[5, 12]), ((1),[3, 12])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hc := S.domain.quad_checked hs (q := (3,4,5,9)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor21 : Polynomial := [((-104397121/100000000),[2]), ((104397121/100000000),[1]), ((151019521/100000000),[2, 11]), ((-151019521/100000000),[1, 11])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 8)
        (c := 0) (d := 1) (e := 2) (by decide +kernel)
      have he0 := exported_hold S hbox hs (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((3049/10000) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := exported_hold S hbox hs (⟨areaIndex (0,1,8),true,(383377/1000000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((6191/10000) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := exported_hold S hbox hs (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((3049/10000) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (3049/10000)) (v := (6191/10000))
        (w := (3049/10000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  have hb := exported_hold S hbox hs (⟨areaIndex (2,4,8),false,(29139/62500)⟩ : Endpoint)
    (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  have hp : 0 ≤ sgArea true (Bracket.eval W (1,2,4)) := by
    rw [signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)]
    exact (S.domain.area_vars (areaIndex (1,2,4))).1
  have hm := mul_le_mul_of_nonneg_right hb hp
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc hm ⊢
  nlinarith only [hc,hm]

def factor22 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor23 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-490353/1000000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(490353/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor24 : Polynomial := [((679633/1000000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(320367/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor25 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]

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
   factor25_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,false,(409387/500000)⟩, ⟨0,1,true,(7591/62500)⟩,
   ⟨1,0,false,(232901/500000)⟩, ⟨1,5,true,(654061/1000000)⟩,
   ⟨2,0,false,(149741/500000)⟩, ⟨2,5,true,(820381/1000000)⟩,
   ⟨3,13,true,(30587/250000)⟩, ⟨4,2,false,(881477/1000000)⟩]

def state0 : Box := [((119863/1000000),(149741/500000)), ((7591/62500),(589857/1000000)), ((347/500),(881477/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((820381/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((30587/250000),(603079/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨4,3,true,(426269/1000000)⟩, ⟨4,12,true,(837813/1000000)⟩,
   ⟨5,3,true,(9054/15625)⟩, ⟨6,13,false,(148063/250000)⟩,
   ⟨7,9,true,(3007/10000)⟩, ⟨8,9,false,(83059/125000)⟩,
   ⟨9,8,true,(12753/50000)⟩, ⟨10,1,true,(14081/50000)⟩]

def state1 : Box := [((119863/1000000),(149741/500000)), ((14081/50000),(589857/1000000)), ((347/500),(881477/1000000)), ((9054/15625),(907/1000)), ((347/500),(881577/1000000)), ((820381/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((12753/50000),(328331/500000)), ((3007/10000),(83059/125000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((837813/1000000),(1)), ((30587/250000),(148063/250000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨10,11,true,(58357/100000)⟩, ⟨11,11,false,(176841/200000)⟩,
   ⟨12,10,true,(62701/200000)⟩, ⟨13,10,false,(338793/500000)⟩,
   ⟨14,8,false,(143279/250000)⟩, ⟨15,10,true,(336769/1000000)⟩,
   ⟨16,9,true,(165043/500000)⟩, ⟨17,11,false,(875681/1000000)⟩]

def state2 : Box := [((119863/1000000),(149741/500000)), ((14081/50000),(589857/1000000)), ((347/500),(881477/1000000)), ((9054/15625),(907/1000)), ((347/500),(881577/1000000)), ((820381/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((12753/50000),(143279/250000)), ((165043/500000),(83059/125000)), ((336769/1000000),(338793/500000)), ((58357/100000),(875681/1000000)), ((837813/1000000),(1)), ((30587/250000),(148063/250000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨18,10,false,(65139/100000)⟩, ⟨19,4,false,(881477/1000000)⟩,
   ⟨20,13,false,(288753/500000)⟩, ⟨21,11,true,(345641/500000)⟩,
   ⟨22,0,true,(38759/250000)⟩, ⟨22,1,false,(570941/1000000)⟩,
   ⟨23,1,true,(323141/1000000)⟩, ⟨2,5,true,(427777/500000)⟩]

def state3 : Box := [((38759/250000),(149741/500000)), ((323141/1000000),(570941/1000000)), ((347/500),(881477/1000000)), ((9054/15625),(907/1000)), ((347/500),(881477/1000000)), ((427777/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((12753/50000),(143279/250000)), ((165043/500000),(83059/125000)), ((336769/1000000),(65139/100000)), ((345641/500000),(875681/1000000)), ((837813/1000000),(1)), ((30587/250000),(288753/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨3,13,true,(83283/500000)⟩, ⟨4,2,false,(437199/500000)⟩,
   ⟨4,12,true,(852731/1000000)⟩, ⟨7,9,true,(344563/1000000)⟩,
   ⟨8,9,false,(332217/500000)⟩, ⟨9,8,true,(265677/1000000)⟩,
   ⟨10,1,true,(40849/125000)⟩, ⟨14,8,false,(26289/50000)⟩]

def state4 : Box := [((38759/250000),(149741/500000)), ((40849/125000),(570941/1000000)), ((347/500),(437199/500000)), ((9054/15625),(907/1000)), ((347/500),(881477/1000000)), ((427777/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((265677/1000000),(26289/50000)), ((344563/1000000),(332217/500000)), ((336769/1000000),(65139/100000)), ((345641/500000),(875681/1000000)), ((852731/1000000),(1)), ((83283/500000),(288753/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨15,10,true,(70699/200000)⟩, ⟨16,9,true,(180397/500000)⟩,
   ⟨17,11,false,(6993/8000)⟩, ⟨18,10,false,(640099/1000000)⟩,
   ⟨19,4,false,(437199/500000)⟩, ⟨20,13,false,(566743/1000000)⟩,
   ⟨22,0,true,(16983/100000)⟩, ⟨22,1,false,(281931/500000)⟩]

def state5 : Box := [((16983/100000),(149741/500000)), ((40849/125000),(281931/500000)), ((347/500),(437199/500000)), ((9054/15625),(907/1000)), ((347/500),(437199/500000)), ((427777/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((265677/1000000),(26289/50000)), ((180397/500000),(332217/500000)), ((70699/200000),(640099/1000000)), ((345641/500000),(6993/8000)), ((852731/1000000),(1)), ((83283/500000),(566743/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨24,3,false,(904417/1000000)⟩, ⟨2,5,true,(217587/250000)⟩,
   ⟨3,13,true,(16983/100000)⟩, ⟨4,2,false,(873399/1000000)⟩,
   ⟨4,12,true,(53393/62500)⟩, ⟨7,9,true,(180757/500000)⟩,
   ⟨8,9,false,(661717/1000000)⟩, ⟨9,8,true,(67603/250000)⟩]

def state6 : Box := [((16983/100000),(149741/500000)), ((40849/125000),(281931/500000)), ((347/500),(873399/1000000)), ((9054/15625),(904417/1000000)), ((347/500),(437199/500000)), ((217587/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((67603/250000),(26289/50000)), ((180757/500000),(661717/1000000)), ((70699/200000),(640099/1000000)), ((345641/500000),(6993/8000)), ((53393/62500),(1)), ((16983/100000),(566743/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨25,8,true,(68303/250000)⟩, ⟨10,1,true,(333561/1000000)⟩,
   ⟨14,8,false,(257591/500000)⟩, ⟨15,10,true,(44489/125000)⟩,
   ⟨16,9,true,(46843/125000)⟩, ⟨17,11,false,(872981/1000000)⟩,
   ⟨18,10,false,(628587/1000000)⟩, ⟨19,4,false,(873399/1000000)⟩]

def state7 : Box := [((16983/100000),(149741/500000)), ((333561/1000000),(281931/500000)), ((347/500),(873399/1000000)), ((9054/15625),(904417/1000000)), ((347/500),(873399/1000000)), ((217587/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68303/250000),(257591/500000)), ((46843/125000),(661717/1000000)), ((44489/125000),(628587/1000000)), ((345641/500000),(872981/1000000)), ((53393/62500),(1)), ((16983/100000),(566743/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨20,13,false,(280713/500000)⟩]

def state8 : Box := [((16983/100000),(149741/500000)), ((333561/1000000),(281931/500000)), ((347/500),(873399/1000000)), ((9054/15625),(904417/1000000)), ((347/500),(873399/1000000)), ((217587/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((68303/250000),(257591/500000)), ((46843/125000),(661717/1000000)), ((44489/125000),(628587/1000000)), ((345641/500000),(872981/1000000)), ((53393/62500),(1)), ((16983/100000),(280713/500000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state8.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  have h7 := refineBox_sound h6 hf cuts7_checked
  exact refineBox_sound h7 hf cuts8_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmppmStage0.Coordinates
