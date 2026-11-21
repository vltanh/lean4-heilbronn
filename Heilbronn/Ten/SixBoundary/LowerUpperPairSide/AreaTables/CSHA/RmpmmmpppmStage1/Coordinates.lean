module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_HA/rmpmmmpppm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12]), ((-209209/500000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,9),true,(209209/500000)⟩ : Endpoint) (by decide +kernel)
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

def factor2 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-24623/62500),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(24623/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-340889/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(340889/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-279/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[4, 5]), ((-1),[1, 5]), ((1),[1]), ((-354511/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,5),true,(354511/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5]), ((-140627/200000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(140627/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((159017/250000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(90983/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2]), ((159017/250000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(159017/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-30981/200000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(30981/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-79789/250000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(79789/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-402279/1000000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(402279/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10]), ((-112003/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(112003/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12]), ((-85303/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(85303/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-6217/40000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(6217/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[8, 13]), ((-1),[0, 8]), ((-1),[9, 12]), ((1),[0, 12]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((-17429581/25000000),[5]), ((17429581/25000000),[0]), ((29800681/25000000),[5, 8]), ((-29800681/25000000),[0, 8])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 5) (b := 0)
        (c := 1) (d := 7) (e := 3) (by decide +kernel)
      have he0 := exported_hold S hbox hs (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((3049/10000) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := exported_hold S hbox hs (⟨areaIndex (0,1,7),true,(116209/500000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((241/500) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := exported_hold S hbox hs (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((3049/10000) : ℝ)^2 ≤ sarea (W 1) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (3049/10000)) (v := (241/500))
        (w := (3049/10000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  have hb := exported_hold S hbox hs (⟨areaIndex (3,5,7),false,(123711/250000)⟩ : Endpoint)
    (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  have hp : 0 ≤ sgArea true (Bracket.eval W (0,3,5)) := by
    rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)]
    exact (S.domain.area_vars (areaIndex (0,3,5))).1
  have hm := mul_le_mul_of_nonneg_right hb hp
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hc hm ⊢
  nlinarith only [hc,hm]

def factor22 : Polynomial := [((325913/500000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(174087/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]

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
   factor22_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(40343/125000)⟩, ⟨1,1,true,(68659/500000)⟩,
   ⟨2,0,false,(37877/62500)⟩, ⟨3,1,false,(70877/200000)⟩,
   ⟨3,2,true,(12829/25000)⟩, ⟨4,3,true,(143611/200000)⟩,
   ⟨4,13,false,(58359/100000)⟩, ⟨5,4,true,(354511/1000000)⟩]

def state0 : Box := [((40343/125000),(37877/62500)), ((68659/500000),(70877/200000)), ((12829/25000),(730227/1000000)), ((143611/200000),(907/1000)), ((354511/1000000),(686911/1000000)), ((808983/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((110271/200000),(398467/500000)), ((10523/40000),(257987/500000)), ((156391/1000000),(525483/1000000)), ((853/2000),(789953/1000000)), ((112999/125000),(1)), ((78929/200000),(58359/100000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,2,false,(178229/250000)⟩, ⟨6,5,true,(414571/500000)⟩,
   ⟨6,12,true,(916819/1000000)⟩, ⟨6,13,true,(52687/125000)⟩,
   ⟨7,4,false,(85541/125000)⟩, ⟨8,4,false,(165349/250000)⟩,
   ⟨9,9,true,(841/3125)⟩, ⟨10,8,true,(283769/500000)⟩]

def state1 : Box := [((40343/125000),(37877/62500)), ((68659/500000),(70877/200000)), ((12829/25000),(178229/250000)), ((143611/200000),(907/1000)), ((354511/1000000),(165349/250000)), ((414571/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((283769/500000),(398467/500000)), ((841/3125),(257987/500000)), ((156391/1000000),(525483/1000000)), ((853/2000),(789953/1000000)), ((916819/1000000),(1)), ((52687/125000),(58359/100000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨11,8,false,(78969/100000)⟩, ⟨12,10,false,(259713/500000)⟩,
   ⟨13,11,true,(429303/1000000)⟩, ⟨14,11,false,(98297/125000)⟩,
   ⟨15,11,false,(47767/62500)⟩, ⟨16,10,true,(93897/500000)⟩,
   ⟨17,11,true,(489981/1000000)⟩, ⟨18,9,false,(62537/125000)⟩]

def state2 : Box := [((40343/125000),(37877/62500)), ((68659/500000),(70877/200000)), ((12829/25000),(178229/250000)), ((143611/200000),(907/1000)), ((354511/1000000),(165349/250000)), ((414571/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((283769/500000),(78969/100000)), ((841/3125),(62537/125000)), ((93897/500000),(259713/500000)), ((489981/1000000),(47767/62500)), ((916819/1000000),(1)), ((52687/125000),(58359/100000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,10,false,(19841/40000)⟩, ⟨20,9,true,(283207/1000000)⟩,
   ⟨21,8,true,(584871/1000000)⟩, ⟨0,0,true,(327753/1000000)⟩,
   ⟨1,1,true,(69171/500000)⟩, ⟨3,1,false,(168537/500000)⟩,
   ⟨3,2,true,(64273/125000)⟩, ⟨4,3,true,(74529/100000)⟩]

def state3 : Box := [((327753/1000000),(37877/62500)), ((69171/500000),(168537/500000)), ((64273/125000),(178229/250000)), ((74529/100000),(907/1000)), ((354511/1000000),(165349/250000)), ((414571/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((584871/1000000),(78969/100000)), ((283207/1000000),(62537/125000)), ((93897/500000),(19841/40000)), ((489981/1000000),(47767/62500)), ((916819/1000000),(1)), ((52687/125000),(58359/100000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨4,13,false,(291603/500000)⟩, ⟨6,2,false,(712259/1000000)⟩,
   ⟨6,5,true,(415033/500000)⟩, ⟨6,12,true,(917443/1000000)⟩,
   ⟨6,13,true,(52831/125000)⟩, ⟨8,4,false,(661021/1000000)⟩,
   ⟨11,8,false,(78063/100000)⟩, ⟨14,11,false,(380327/500000)⟩]

def state4 : Box := [((327753/1000000),(37877/62500)), ((69171/500000),(168537/500000)), ((64273/125000),(712259/1000000)), ((74529/100000),(907/1000)), ((354511/1000000),(661021/1000000)), ((415033/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((584871/1000000),(78063/100000)), ((283207/1000000),(62537/125000)), ((93897/500000),(19841/40000)), ((489981/1000000),(380327/500000)), ((917443/1000000),(1)), ((52831/125000),(291603/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨15,11,false,(751123/1000000)⟩, ⟨16,10,true,(37971/200000)⟩,
   ⟨17,11,true,(62503/125000)⟩, ⟨18,9,false,(249841/500000)⟩,
   ⟨19,10,false,(487399/1000000)⟩, ⟨20,9,true,(298269/1000000)⟩,
   ⟨0,0,true,(334629/1000000)⟩, ⟨1,1,true,(139771/1000000)⟩]

def state5 : Box := [((334629/1000000),(37877/62500)), ((139771/1000000),(168537/500000)), ((64273/125000),(712259/1000000)), ((74529/100000),(907/1000)), ((354511/1000000),(661021/1000000)), ((415033/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((584871/1000000),(78063/100000)), ((298269/1000000),(249841/500000)), ((37971/200000),(487399/1000000)), ((62503/125000),(751123/1000000)), ((917443/1000000),(1)), ((52831/125000),(291603/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨22,0,false,(120099/200000)⟩, ⟨3,1,false,(336417/1000000)⟩,
   ⟨3,2,true,(515613/1000000)⟩, ⟨4,3,true,(37349/50000)⟩,
   ⟨4,13,false,(145667/250000)⟩, ⟨6,2,false,(711341/1000000)⟩,
   ⟨6,5,true,(831367/1000000)⟩, ⟨6,12,true,(229579/250000)⟩]

def state6 : Box := [((334629/1000000),(120099/200000)), ((139771/1000000),(336417/1000000)), ((515613/1000000),(711341/1000000)), ((37349/50000),(907/1000)), ((354511/1000000),(661021/1000000)), ((831367/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((584871/1000000),(78063/100000)), ((298269/1000000),(249841/500000)), ((37971/200000),(487399/1000000)), ((62503/125000),(751123/1000000)), ((229579/250000),(1)), ((52831/125000),(145667/250000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨6,13,true,(53031/125000)⟩, ⟨8,4,false,(660501/1000000)⟩,
   ⟨11,8,false,(155987/200000)⟩, ⟨15,11,false,(375081/500000)⟩,
   ⟨16,10,true,(38069/200000)⟩, ⟨17,11,true,(506117/1000000)⟩,
   ⟨18,9,false,(497069/1000000)⟩, ⟨19,10,false,(486533/1000000)⟩]

def state7 : Box := [((334629/1000000),(120099/200000)), ((139771/1000000),(336417/1000000)), ((515613/1000000),(711341/1000000)), ((37349/50000),(907/1000)), ((354511/1000000),(660501/1000000)), ((831367/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((584871/1000000),(155987/200000)), ((298269/1000000),(497069/1000000)), ((38069/200000),(486533/1000000)), ((506117/1000000),(375081/500000)), ((229579/250000),(1)), ((53031/125000),(145667/250000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨20,9,true,(18687/62500)⟩]

def state8 : Box := [((334629/1000000),(120099/200000)), ((139771/1000000),(336417/1000000)), ((515613/1000000),(711341/1000000)), ((37349/50000),(907/1000)), ((354511/1000000),(660501/1000000)), ((831367/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((584871/1000000),(155987/200000)), ((18687/62500),(497069/1000000)), ((38069/200000),(486533/1000000)), ((506117/1000000),(375081/500000)), ((229579/250000),(1)), ((53031/125000),(145667/250000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmpppmStage1.Coordinates
