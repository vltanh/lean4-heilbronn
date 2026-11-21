module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmpStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_FH/rmpmmp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmpStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-347/500),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor1 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor2 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12]), ((-11359/31250),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),true,(11359/31250)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor3 : Polynomial := [((175893/250000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(74107/250000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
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

def factor5 : Polynomial := [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2]), ((-165537/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(165537/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor6 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((360047/500000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(360047/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor7 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((360047/500000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(139953/500000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor8 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-16717/50000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(16717/50000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor9 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor10 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-405311/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(405311/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor11 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-23477/250000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(23477/250000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor12 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-352213/1000000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(352213/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor13 : Polynomial := [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1]), ((-38097/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(38097/250000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor14 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((-29981/200000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(29981/200000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor15 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((13453/31250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),false,(13453/31250)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor16 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((82343/200000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),false,(82343/200000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor17 : Polynomial := [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8]), ((-26691/250000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(26691/250000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor18 : Polynomial := [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10]), ((-372751/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,8),true,(372751/1000000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor19 : Polynomial := [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor20 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor21 : Polynomial := [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8]), ((-21263/62500),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(21263/62500)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor22 : Polynomial := [((1),[3]), ((-1),[0])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hae]

def factor23 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor24 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor26 : Polynomial := [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10]), ((-93/1000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor26.eval phys := by
  unfold factor26
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factor27 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-27607/250000),[])]

theorem factor27_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor27.eval phys := by
  unfold factor27
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(27607/250000)⟩ : Endpoint) (by decide +kernel)
  have he := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← he] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]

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
   factor27_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(89249/250000)⟩, ⟨0,4,true,(713493/1000000)⟩,
   ⟨1,1,true,(144633/1000000)⟩, ⟨1,5,true,(514661/1000000)⟩,
   ⟨2,13,true,(152353/1000000)⟩, ⟨3,3,false,(421371/500000)⟩,
   ⟨4,2,false,(432647/500000)⟩, ⟨4,3,true,(228137/500000)⟩]

def state0 : Box := [((89249/250000),(168467/200000)), ((144633/1000000),(589857/1000000)), ((347/500),(432647/500000)), ((228137/500000),(421371/500000)), ((713493/1000000),(881577/1000000)), ((514661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((152353/1000000),(603079/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨4,12,true,(859673/1000000)⟩, ⟨4,13,false,(538821/1000000)⟩,
   ⟨5,12,true,(431253/500000)⟩, ⟨6,3,false,(405337/500000)⟩,
   ⟨7,3,false,(802587/1000000)⟩, ⟨8,9,false,(155187/250000)⟩,
   ⟨9,9,true,(32339/200000)⟩, ⟨10,10,true,(247217/1000000)⟩]

def state1 : Box := [((89249/250000),(168467/200000)), ((144633/1000000),(589857/1000000)), ((347/500),(432647/500000)), ((228137/500000),(802587/1000000)), ((713493/1000000),(881577/1000000)), ((514661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((32339/200000),(155187/250000)), ((247217/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((431253/500000),(1)), ((152353/1000000),(538821/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨11,11,false,(446739/500000)⟩, ⟨12,11,true,(46919/100000)⟩,
   ⟨13,8,false,(309277/500000)⟩, ⟨14,10,false,(350299/500000)⟩,
   ⟨15,8,true,(53331/200000)⟩, ⟨16,10,true,(29143/100000)⟩,
   ⟨17,9,true,(24081/125000)⟩, ⟨18,11,true,(62341/125000)⟩]

def state2 : Box := [((89249/250000),(168467/200000)), ((144633/1000000),(589857/1000000)), ((347/500),(432647/500000)), ((228137/500000),(802587/1000000)), ((713493/1000000),(881577/1000000)), ((514661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((53331/200000),(309277/500000)), ((24081/125000),(155187/250000)), ((29143/100000),(350299/500000)), ((62341/125000),(446739/500000)), ((431253/500000),(1)), ((152353/1000000),(538821/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,11,false,(433403/500000)⟩, ⟨20,11,true,(113351/200000)⟩,
   ⟨21,9,false,(141763/250000)⟩, ⟨22,0,false,(802587/1000000)⟩,
   ⟨23,2,true,(713493/1000000)⟩, ⟨23,4,false,(432647/500000)⟩,
   ⟨24,1,false,(536499/1000000)⟩, ⟨0,0,true,(29939/62500)⟩]

def state3 : Box := [((29939/62500),(802587/1000000)), ((144633/1000000),(536499/1000000)), ((713493/1000000),(432647/500000)), ((228137/500000),(802587/1000000)), ((713493/1000000),(432647/500000)), ((514661/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((53331/200000),(309277/500000)), ((24081/125000),(141763/250000)), ((29143/100000),(350299/500000)), ((113351/200000),(433403/500000)), ((431253/500000),(1)), ((152353/1000000),(538821/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨0,4,true,(36637/50000)⟩, ⟨1,1,true,(178511/1000000)⟩,
   ⟨1,5,true,(65237/100000)⟩, ⟨2,13,true,(37433/200000)⟩,
   ⟨3,3,false,(392737/500000)⟩, ⟨4,2,false,(422281/500000)⟩,
   ⟨4,3,true,(127941/250000)⟩, ⟨4,12,true,(450081/500000)⟩]

def state4 : Box := [((29939/62500),(802587/1000000)), ((178511/1000000),(536499/1000000)), ((713493/1000000),(422281/500000)), ((127941/250000),(392737/500000)), ((36637/50000),(432647/500000)), ((65237/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((53331/200000),(309277/500000)), ((24081/125000),(141763/250000)), ((29143/100000),(350299/500000)), ((113351/200000),(433403/500000)), ((450081/500000),(1)), ((37433/200000),(538821/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨4,13,false,(3687/8000)⟩, ⟨6,3,false,(747289/1000000)⟩,
   ⟨7,3,false,(186199/250000)⟩, ⟨9,9,true,(4343/20000)⟩,
   ⟨10,10,true,(12869/31250)⟩, ⟨25,8,false,(26839/50000)⟩,
   ⟨26,10,false,(172651/250000)⟩, ⟨14,10,false,(167899/250000)⟩]

def state5 : Box := [((29939/62500),(802587/1000000)), ((178511/1000000),(536499/1000000)), ((713493/1000000),(422281/500000)), ((127941/250000),(186199/250000)), ((36637/50000),(432647/500000)), ((65237/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((53331/200000),(26839/50000)), ((4343/20000),(141763/250000)), ((12869/31250),(167899/250000)), ((113351/200000),(433403/500000)), ((450081/500000),(1)), ((37433/200000),(3687/8000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨15,8,true,(35897/125000)⟩, ⟨17,9,true,(268277/1000000)⟩,
   ⟨27,11,true,(301467/500000)⟩, ⟨19,11,false,(428303/500000)⟩,
   ⟨20,11,true,(650939/1000000)⟩, ⟨21,9,false,(531881/1000000)⟩,
   ⟨22,0,false,(186199/250000)⟩, ⟨23,2,true,(36637/50000)⟩]

def state6 : Box := [((29939/62500),(186199/250000)), ((178511/1000000),(536499/1000000)), ((36637/50000),(422281/500000)), ((127941/250000),(186199/250000)), ((36637/50000),(432647/500000)), ((65237/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35897/125000),(26839/50000)), ((268277/1000000),(531881/1000000)), ((12869/31250),(167899/250000)), ((650939/1000000),(428303/500000)), ((450081/500000),(1)), ((37433/200000),(3687/8000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨23,4,false,(422281/500000)⟩, ⟨24,1,false,(100107/200000)⟩,
   ⟨0,0,true,(281177/500000)⟩, ⟨0,1,true,(127297/500000)⟩,
   ⟨0,4,true,(76029/100000)⟩, ⟨1,5,true,(149631/200000)⟩,
   ⟨2,13,true,(224409/1000000)⟩, ⟨4,2,false,(821287/1000000)⟩]

def state7 : Box := [((281177/500000),(186199/250000)), ((127297/500000),(100107/200000)), ((36637/50000),(821287/1000000)), ((127941/250000),(186199/250000)), ((76029/100000),(422281/500000)), ((149631/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35897/125000),(26839/50000)), ((268277/1000000),(531881/1000000)), ((12869/31250),(167899/250000)), ((650939/1000000),(428303/500000)), ((450081/500000),(1)), ((224409/1000000),(3687/8000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨4,3,true,(17887/31250)⟩, ⟨4,12,true,(234533/250000)⟩,
   ⟨4,13,false,(396821/1000000)⟩, ⟨6,3,false,(178497/250000)⟩,
   ⟨9,8,true,(336123/1000000)⟩, ⟨9,9,true,(327003/1000000)⟩,
   ⟨10,10,true,(229417/500000)⟩, ⟨25,8,false,(249091/500000)⟩]

def state8 : Box := [((281177/500000),(186199/250000)), ((127297/500000),(100107/200000)), ((36637/50000),(821287/1000000)), ((17887/31250),(178497/250000)), ((76029/100000),(422281/500000)), ((149631/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((336123/1000000),(249091/500000)), ((327003/1000000),(531881/1000000)), ((229417/500000),(167899/250000)), ((650939/1000000),(428303/500000)), ((234533/250000),(1)), ((224409/1000000),(396821/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨26,10,false,(158143/250000)⟩, ⟨27,11,true,(84673/125000)⟩,
   ⟨19,11,false,(104351/125000)⟩, ⟨20,11,true,(729967/1000000)⟩,
   ⟨21,9,false,(15391/31250)⟩, ⟨22,0,false,(178497/250000)⟩,
   ⟨23,2,true,(76029/100000)⟩, ⟨23,4,false,(821287/1000000)⟩]

def state9 : Box := [((281177/500000),(178497/250000)), ((127297/500000),(100107/200000)), ((76029/100000),(821287/1000000)), ((17887/31250),(178497/250000)), ((76029/100000),(821287/1000000)), ((149631/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((336123/1000000),(249091/500000)), ((327003/1000000),(15391/31250)), ((229417/500000),(158143/250000)), ((729967/1000000),(104351/125000)), ((234533/250000),(1)), ((224409/1000000),(396821/1000000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨24,1,false,(478983/1000000)⟩]

def state10 : Box := [((281177/500000),(178497/250000)), ((127297/500000),(478983/1000000)), ((76029/100000),(821287/1000000)), ((17887/31250),(178497/250000)), ((76029/100000),(821287/1000000)), ((149631/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((336123/1000000),(249091/500000)), ((327003/1000000),(15391/31250)), ((229417/500000),(158143/250000)), ((729967/1000000),(104351/125000)), ((234533/250000),(1)), ((224409/1000000),(396821/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmpmmpStage0.Coordinates
