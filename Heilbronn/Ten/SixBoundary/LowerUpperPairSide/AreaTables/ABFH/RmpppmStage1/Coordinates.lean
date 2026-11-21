module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_FH/rmpppm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-117919/200000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(117919/200000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor1 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-117579/500000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(117579/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-554869/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(554869/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-360729/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(360729/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor4 : Polynomial := [((-37753/62500),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),false,(24747/62500)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor5 : Polynomial := [((1),[5]), ((-1),[0]), ((-326233/500000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(326233/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor7 : Polynomial := [((-1),[2]), ((1),[1]), ((50733/125000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(50733/125000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor8 : Polynomial := [((1),[4, 5]), ((-1),[1, 5]), ((1),[1]), ((-760103/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(760103/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor9 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor10 : Polynomial := [((1),[5]), ((-1),[2, 5]), ((1),[2, 3]), ((-4859/6250),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),true,(4859/6250)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor11 : Polynomial := [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-4859/6250),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),false,(1391/6250)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor12 : Polynomial := [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8]), ((-42929/200000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,7),true,(42929/200000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-26199/62500),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(26199/62500)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor14 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-322371/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(322371/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor15 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-457599/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(457599/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor16 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-133461/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(133461/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor17 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-344729/1000000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(344729/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor18 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-400123/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(400123/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor19 : Polynomial := [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor20 : Polynomial := [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10]), ((-107689/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(107689/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor21 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-212679/500000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(212679/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor22 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor23 : Polynomial := [((907/1000),[12]), ((-305362487/387941000),[2]), ((-82578513/387941000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hbl : (21139/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (881577/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((387941/500000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (119863/1000000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor24 : Polynomial := [((-2041121/1562500),[2]), ((2041121/1562500),[1]), ((41357761/25000000),[2, 11]), ((-41357761/25000000),[1, 11])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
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
      have he1 := exported_hold S hbox hs (⟨areaIndex (0,1,8),true,(457599/1000000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((1691/2500) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := exported_hold S hbox hs (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((3049/10000) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (3049/10000)) (v := (1691/2500))
        (w := (3049/10000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  have hb := exported_hold S hbox hs (⟨areaIndex (2,4,8),false,(347993/1000000)⟩ : Endpoint)
    (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  have hp : 0 ≤ sgArea true (Bracket.eval W (1,2,4)) := by
    rw [signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)]
    exact (S.domain.area_vars (areaIndex (1,2,4))).1
  have hm := mul_le_mul_of_nonneg_right hb hp
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc hm ⊢
  nlinarith only [hc,hm]

def factor25 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor26 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-93/1000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor27 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((907/1000),[]), ((1),[3, 10])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor28 : Polynomial := [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8]), ((-93/1000),[])]

theorem factor28_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor28.eval phys := by
  unfold factor28
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor29 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor29_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor29.eval phys := by
  unfold factor29
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor30 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor30_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor30.eval phys := by
  unfold factor30
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor31 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor31_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor31.eval phys := by
  unfold factor31
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor32 : Polynomial := [((1),[3, 12]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor32_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor32.eval phys := by
  unfold factor32
  have hb := S.ear_bounds.right_box_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor33 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((907/1000),[]), ((1),[3, 12])]

theorem factor33_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor33.eval phys := by
  unfold factor33
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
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
  [⟨0,1,true,(132627/500000)⟩, ⟨1,1,true,(267183/1000000)⟩,
   ⟨2,0,false,(74119/200000)⟩, ⟨2,5,true,(187317/250000)⟩,
   ⟨3,13,false,(546271/1000000)⟩, ⟨4,3,true,(635407/1000000)⟩,
   ⟨5,0,false,(173767/500000)⟩, ⟨5,5,true,(772329/1000000)⟩]

def state0 : Box := [((119863/1000000),(173767/500000)), ((267183/1000000),(589857/1000000)), ((703031/1000000),(881577/1000000)), ((635407/1000000),(907/1000)), ((703031/1000000),(881577/1000000)), ((772329/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((49219/200000),(8318/15625)), ((35587/125000),(79493/125000)), ((280309/1000000),(656453/1000000)), ((171589/250000),(27523/31250)), ((211203/250000),(1)), ((119863/1000000),(546271/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,13,true,(18921/125000)⟩, ⟨7,1,true,(297167/1000000)⟩,
   ⟨8,4,true,(760103/1000000)⟩, ⟨9,2,false,(35077/40000)⟩,
   ⟨9,12,true,(855127/1000000)⟩, ⟨10,3,true,(683427/1000000)⟩,
   ⟨11,3,true,(707197/1000000)⟩, ⟨12,9,true,(187789/500000)⟩]

def state1 : Box := [((119863/1000000),(173767/500000)), ((297167/1000000),(589857/1000000)), ((703031/1000000),(35077/40000)), ((707197/1000000),(907/1000)), ((760103/1000000),(881577/1000000)), ((772329/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((49219/200000),(8318/15625)), ((187789/500000),(79493/125000)), ((280309/1000000),(656453/1000000)), ((171589/250000),(27523/31250)), ((855127/1000000),(1)), ((18921/125000),(546271/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,9,false,(524507/1000000)⟩, ⟨14,8,true,(366273/1000000)⟩,
   ⟨15,1,true,(215171/500000)⟩, ⟨15,11,true,(368271/500000)⟩,
   ⟨16,11,false,(212153/250000)⟩, ⟨17,10,true,(97919/250000)⟩,
   ⟨18,10,true,(431459/1000000)⟩, ⟨19,8,false,(130357/250000)⟩]

def state2 : Box := [((119863/1000000),(173767/500000)), ((215171/500000),(589857/1000000)), ((703031/1000000),(35077/40000)), ((707197/1000000),(907/1000)), ((760103/1000000),(881577/1000000)), ((772329/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((366273/1000000),(130357/250000)), ((187789/500000),(524507/1000000)), ((431459/1000000),(656453/1000000)), ((368271/500000),(212153/250000)), ((855127/1000000),(1)), ((18921/125000),(546271/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨20,10,false,(621799/1000000)⟩, ⟨21,10,true,(245253/500000)⟩,
   ⟨22,2,true,(760103/1000000)⟩, ⟨22,4,false,(35077/40000)⟩,
   ⟨23,12,true,(447171/500000)⟩, ⟨24,11,true,(197411/250000)⟩,
   ⟨25,0,true,(208247/1000000)⟩, ⟨0,1,true,(436549/1000000)⟩]

def state3 : Box := [((208247/1000000),(173767/500000)), ((436549/1000000),(589857/1000000)), ((760103/1000000),(35077/40000)), ((707197/1000000),(907/1000)), ((760103/1000000),(35077/40000)), ((772329/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((366273/1000000),(130357/250000)), ((187789/500000),(524507/1000000)), ((245253/500000),(621799/1000000)), ((197411/250000),(212153/250000)), ((447171/500000),(1)), ((18921/125000),(546271/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨2,5,true,(84099/100000)⟩, ⟨5,5,true,(860713/1000000)⟩,
   ⟨6,13,true,(211183/1000000)⟩, ⟨9,2,false,(173269/200000)⟩,
   ⟨9,12,true,(183699/200000)⟩, ⟨9,13,false,(259667/500000)⟩,
   ⟨12,9,true,(388051/1000000)⟩, ⟨13,9,false,(104397/200000)⟩]

def state4 : Box := [((208247/1000000),(173767/500000)), ((436549/1000000),(589857/1000000)), ((760103/1000000),(173269/200000)), ((707197/1000000),(907/1000)), ((760103/1000000),(35077/40000)), ((860713/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((366273/1000000),(130357/250000)), ((388051/1000000),(104397/200000)), ((245253/500000),(621799/1000000)), ((197411/250000),(212153/250000)), ((183699/200000),(1)), ((211183/1000000),(259667/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨14,8,true,(407161/1000000)⟩, ⟨26,8,true,(407183/1000000)⟩,
   ⟨26,9,true,(196309/500000)⟩, ⟨15,1,true,(240983/500000)⟩,
   ⟨27,3,false,(842223/1000000)⟩, ⟨16,11,false,(13247/15625)⟩,
   ⟨19,8,false,(499829/1000000)⟩, ⟨20,10,false,(37821/62500)⟩]

def state5 : Box := [((208247/1000000),(173767/500000)), ((240983/500000),(589857/1000000)), ((760103/1000000),(173269/200000)), ((707197/1000000),(842223/1000000)), ((760103/1000000),(35077/40000)), ((860713/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((407183/1000000),(499829/1000000)), ((196309/500000),(104397/200000)), ((245253/500000),(37821/62500)), ((197411/250000),(13247/15625)), ((183699/200000),(1)), ((211183/1000000),(259667/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨21,10,true,(498709/1000000)⟩, ⟨28,9,false,(250897/500000)⟩,
   ⟨29,4,true,(152559/200000)⟩, ⟨29,10,false,(590901/1000000)⟩,
   ⟨30,3,true,(19117/25000)⟩, ⟨30,5,true,(115357/125000)⟩,
   ⟨30,11,false,(207079/250000)⟩, ⟨22,2,true,(152559/200000)⟩]

def state6 : Box := [((208247/1000000),(173767/500000)), ((240983/500000),(589857/1000000)), ((152559/200000),(173269/200000)), ((19117/25000),(842223/1000000)), ((152559/200000),(35077/40000)), ((115357/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((407183/1000000),(499829/1000000)), ((196309/500000),(250897/500000)), ((498709/1000000),(590901/1000000)), ((197411/250000),(207079/250000)), ((183699/200000),(1)), ((211183/1000000),(259667/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨22,4,false,(173269/200000)⟩, ⟨31,1,false,(69789/125000)⟩,
   ⟨32,12,true,(461827/500000)⟩, ⟨25,0,true,(60487/250000)⟩,
   ⟨3,13,false,(240747/500000)⟩, ⟨6,13,true,(60487/250000)⟩,
   ⟨9,2,false,(52817/62500)⟩, ⟨9,12,true,(941359/1000000)⟩]

def state7 : Box := [((60487/250000),(173767/500000)), ((240983/500000),(69789/125000)), ((152559/200000),(52817/62500)), ((19117/25000),(842223/1000000)), ((152559/200000),(173269/200000)), ((115357/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((407183/1000000),(499829/1000000)), ((196309/500000),(250897/500000)), ((498709/1000000),(590901/1000000)), ((197411/250000),(207079/250000)), ((941359/1000000),(1)), ((60487/250000),(240747/500000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨9,13,false,(225079/500000)⟩, ⟨33,4,false,(172097/200000)⟩,
   ⟨12,9,true,(409797/1000000)⟩, ⟨14,8,true,(212631/500000)⟩,
   ⟨26,8,true,(224403/500000)⟩, ⟨26,9,true,(88013/200000)⟩,
   ⟨15,1,true,(262323/500000)⟩, ⟨15,10,true,(269113/500000)⟩]

def state8 : Box := [((60487/250000),(173767/500000)), ((262323/500000),(69789/125000)), ((152559/200000),(52817/62500)), ((19117/25000),(842223/1000000)), ((152559/200000),(172097/200000)), ((115357/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224403/500000),(499829/1000000)), ((88013/200000),(250897/500000)), ((269113/500000),(590901/1000000)), ((197411/250000),(207079/250000)), ((941359/1000000),(1)), ((60487/250000),(225079/500000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨15,11,true,(31973/40000)⟩, ⟨27,3,false,(798291/1000000)⟩,
   ⟨27,10,false,(292127/500000)⟩, ⟨19,1,true,(525471/1000000)⟩,
   ⟨19,8,false,(57719/125000)⟩, ⟨19,10,true,(140721/250000)⟩]

def state9 : Box := [((60487/250000),(173767/500000)), ((525471/1000000),(69789/125000)), ((152559/200000),(52817/62500)), ((19117/25000),(798291/1000000)), ((152559/200000),(172097/200000)), ((115357/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224403/500000),(57719/125000)), ((88013/200000),(250897/500000)), ((140721/250000),(292127/500000)), ((31973/40000),(207079/250000)), ((941359/1000000),(1)), ((60487/250000),(225079/500000))]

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
  have h0 := factor20_nonneg S hbox hs
  have h1 := IntervalCertificate.Polynomial.le_of_corners (p := factor20)
    (by decide +kernel) state9.lower state9.upper phys (-9507860437/1000000000000) (fun i _ => hb i) (by decide +kernel)
  linarith only [h0,h1]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpppmStage1.Coordinates
