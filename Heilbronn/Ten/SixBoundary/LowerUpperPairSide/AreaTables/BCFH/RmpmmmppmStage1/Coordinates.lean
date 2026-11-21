module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight

/-! The coordinate refinements following BC_FH/rmpmmmppm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-125903/250000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(125903/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor2 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-370159/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(370159/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2]), ((-1),[1]), ((-96267/200000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(96267/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-328219/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(328219/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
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

def factor7 : Polynomial := [((-176011/250000),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(73989/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((144053/200000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(144053/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-176011/250000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(176011/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((144053/200000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(55947/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-5209/40000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(5209/40000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-79403/250000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(79403/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-46869/500000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(46869/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-36633/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(36633/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-80063/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(80063/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor19 : Polynomial := [((775559/1000000),[12]), ((-199647731/309000000),[2]), ((-68737/309000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hbl : (27787/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (10717/12500) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((28737/40000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (775559/1000000)) (kL := (64643/500000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor20 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor21 : Polynomial := [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8]), ((230117/500000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),false,(230117/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((907/1000),[]), ((1),[3, 10])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor24 : Polynomial := [((-1),[8, 11]), ((1),[2, 11]), ((1),[9, 10]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor24.eval phys := by
  unfold factor24
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor25 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((-93/1000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor25.eval phys := by
  unfold factor25
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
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
  [⟨0,0,true,(45501/125000)⟩, ⟨1,0,false,(691179/1000000)⟩,
   ⟨1,1,true,(36557/250000)⟩, ⟨1,5,true,(672829/1000000)⟩,
   ⟨2,13,true,(130777/1000000)⟩, ⟨3,2,true,(155877/250000)⟩,
   ⟨4,2,true,(627563/1000000)⟩, ⟨5,13,false,(3129/8000)⟩]

def state0 : Box := [((45501/125000),(691179/1000000)), ((36557/250000),(60229/200000)), ((627563/1000000),(10717/12500)), ((629457/1000000),(775559/1000000)), ((613801/1000000),(10717/12500)), ((672829/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225739/500000),(178589/250000)), ((173501/1000000),(16411/40000)), ((354109/1000000),(702923/1000000)), ((180853/250000),(450957/500000)), ((49647/62500),(1)), ((130777/1000000),(3129/8000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,2,false,(427883/500000)⟩, ⟨6,12,true,(810277/1000000)⟩,
   ⟨7,4,true,(614729/1000000)⟩, ⟨8,3,false,(748417/1000000)⟩,
   ⟨9,4,true,(630267/1000000)⟩, ⟨10,3,false,(748093/1000000)⟩,
   ⟨11,9,true,(91767/500000)⟩, ⟨12,10,true,(73541/200000)⟩]

def state1 : Box := [((45501/125000),(691179/1000000)), ((36557/250000),(60229/200000)), ((627563/1000000),(427883/500000)), ((629457/1000000),(748093/1000000)), ((630267/1000000),(10717/12500)), ((672829/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225739/500000),(178589/250000)), ((91767/500000),(16411/40000)), ((73541/200000),(702923/1000000)), ((180853/250000),(450957/500000)), ((810277/1000000),(1)), ((130777/1000000),(3129/8000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,11,false,(890667/1000000)⟩, ⟨14,8,false,(11092/15625)⟩,
   ⟨15,10,false,(34853/50000)⟩, ⟨16,8,true,(120001/250000)⟩,
   ⟨16,9,false,(384963/1000000)⟩, ⟨17,11,true,(183899/250000)⟩,
   ⟨18,2,true,(630267/1000000)⟩, ⟨18,4,false,(427883/500000)⟩]

def state2 : Box := [((45501/125000),(691179/1000000)), ((36557/250000),(60229/200000)), ((630267/1000000),(427883/500000)), ((629457/1000000),(748093/1000000)), ((630267/1000000),(427883/500000)), ((672829/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((120001/250000),(11092/15625)), ((91767/500000),(384963/1000000)), ((73541/200000),(34853/50000)), ((183899/250000),(890667/1000000)), ((810277/1000000),(1)), ((130777/1000000),(3129/8000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,12,true,(811893/1000000)⟩, ⟨20,1,false,(137743/500000)⟩,
   ⟨20,3,true,(317417/500000)⟩, ⟨0,0,true,(39313/100000)⟩,
   ⟨1,0,false,(132483/200000)⟩, ⟨1,1,true,(30649/200000)⟩,
   ⟨1,5,true,(146143/200000)⟩, ⟨2,13,true,(6619/50000)⟩]

def state3 : Box := [((39313/100000),(132483/200000)), ((30649/200000),(137743/500000)), ((630267/1000000),(427883/500000)), ((317417/500000),(748093/1000000)), ((630267/1000000),(427883/500000)), ((146143/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((120001/250000),(11092/15625)), ((91767/500000),(384963/1000000)), ((73541/200000),(34853/50000)), ((183899/250000),(890667/1000000)), ((811893/1000000),(1)), ((6619/50000),(3129/8000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨3,2,true,(40503/62500)⟩, ⟨5,13,false,(180237/500000)⟩,
   ⟨6,2,false,(212239/250000)⟩, ⟨6,12,true,(208661/250000)⟩,
   ⟨8,3,false,(359203/500000)⟩, ⟨9,4,true,(8133/12500)⟩,
   ⟨11,9,true,(93591/500000)⟩, ⟨12,10,true,(7691/20000)⟩]

def state4 : Box := [((39313/100000),(132483/200000)), ((30649/200000),(137743/500000)), ((40503/62500),(212239/250000)), ((317417/500000),(359203/500000)), ((8133/12500),(427883/500000)), ((146143/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((120001/250000),(11092/15625)), ((93591/500000),(384963/1000000)), ((7691/20000),(34853/50000)), ((183899/250000),(890667/1000000)), ((208661/250000),(1)), ((6619/50000),(180237/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨13,11,false,(27827/31250)⟩, ⟨14,8,false,(352523/500000)⟩,
   ⟨15,10,false,(138979/200000)⟩, ⟨21,10,true,(41653/100000)⟩,
   ⟨16,8,true,(503321/1000000)⟩, ⟨16,9,false,(35833/100000)⟩,
   ⟨17,11,true,(757087/1000000)⟩, ⟨22,9,true,(634/3125)⟩]

def state5 : Box := [((39313/100000),(132483/200000)), ((30649/200000),(137743/500000)), ((40503/62500),(212239/250000)), ((317417/500000),(359203/500000)), ((8133/12500),(427883/500000)), ((146143/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((503321/1000000),(352523/500000)), ((634/3125),(35833/100000)), ((41653/100000),(138979/200000)), ((757087/1000000),(27827/31250)), ((208661/250000),(1)), ((6619/50000),(180237/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨18,2,true,(8133/12500)⟩, ⟨18,4,false,(212239/250000)⟩,
   ⟨20,1,false,(245547/1000000)⟩, ⟨20,3,true,(128019/200000)⟩,
   ⟨0,0,true,(213839/500000)⟩, ⟨1,0,false,(310627/500000)⟩,
   ⟨1,1,true,(32499/200000)⟩, ⟨1,5,true,(100803/125000)⟩]

def state6 : Box := [((213839/500000),(310627/500000)), ((32499/200000),(245547/1000000)), ((8133/12500),(212239/250000)), ((128019/200000),(359203/500000)), ((8133/12500),(212239/250000)), ((100803/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((503321/1000000),(352523/500000)), ((634/3125),(35833/100000)), ((41653/100000),(138979/200000)), ((757087/1000000),(27827/31250)), ((208661/250000),(1)), ((6619/50000),(180237/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨2,13,true,(135477/1000000)⟩, ⟨3,2,true,(135549/200000)⟩,
   ⟨5,13,false,(163253/500000)⟩, ⟨6,2,false,(840461/1000000)⟩,
   ⟨6,12,true,(867969/1000000)⟩, ⟨8,3,false,(703911/1000000)⟩,
   ⟨9,4,true,(335649/500000)⟩, ⟨23,10,false,(277/400)⟩]

def state7 : Box := [((213839/500000),(310627/500000)), ((32499/200000),(245547/1000000)), ((135549/200000),(840461/1000000)), ((128019/200000),(703911/1000000)), ((335649/500000),(212239/250000)), ((100803/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((503321/1000000),(352523/500000)), ((634/3125),(35833/100000)), ((41653/100000),(277/400)), ((757087/1000000),(27827/31250)), ((867969/1000000),(1)), ((135477/1000000),(163253/500000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨13,11,false,(177917/200000)⟩, ⟨24,8,false,(351087/500000)⟩,
   ⟨14,8,false,(348487/500000)⟩, ⟨15,10,false,(687893/1000000)⟩,
   ⟨21,10,true,(4863/10000)⟩, ⟨21,11,false,(875611/1000000)⟩,
   ⟨16,8,true,(267999/500000)⟩, ⟨16,9,false,(169089/500000)⟩]

def state8 : Box := [((213839/500000),(310627/500000)), ((32499/200000),(245547/1000000)), ((135549/200000),(840461/1000000)), ((128019/200000),(703911/1000000)), ((335649/500000),(212239/250000)), ((100803/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((267999/500000),(348487/500000)), ((634/3125),(169089/500000)), ((4863/10000),(687893/1000000)), ((757087/1000000),(875611/1000000)), ((867969/1000000),(1)), ((135477/1000000),(163253/500000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨17,11,true,(785007/1000000)⟩, ⟨25,10,false,(680899/1000000)⟩,
   ⟨22,9,true,(230263/1000000)⟩, ⟨18,4,false,(840461/1000000)⟩,
   ⟨20,1,false,(230011/1000000)⟩, ⟨20,3,true,(129433/200000)⟩]

def state9 : Box := [((213839/500000),(310627/500000)), ((32499/200000),(230011/1000000)), ((135549/200000),(840461/1000000)), ((129433/200000),(703911/1000000)), ((335649/500000),(840461/1000000)), ((100803/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((267999/500000),(348487/500000)), ((230263/1000000),(169089/500000)), ((4863/10000),(680899/1000000)), ((785007/1000000),(875611/1000000)), ((867969/1000000),(1)), ((135477/1000000),(163253/500000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage1.Coordinates
