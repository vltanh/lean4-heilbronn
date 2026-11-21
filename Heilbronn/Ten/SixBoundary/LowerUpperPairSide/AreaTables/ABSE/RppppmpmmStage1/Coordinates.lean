module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_SE/rppppmpmm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 3]), ((-1),[0, 1]), ((1),[0]), ((-176757/250000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(176757/250000)⟩ : Endpoint) (by decide +kernel)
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

def factor2 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12]), ((-406693/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),true,(406693/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 3]), ((-1),[0, 2]), ((1),[0]), ((-176757/250000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(176757/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-425823/1000000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(425823/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2]), ((-1),[1]), ((-342153/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(342153/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor7 : Polynomial := [((-74613/100000),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(25387/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-159449/500000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(159449/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-76059/200000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(76059/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10]), ((-107223/1000000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,8),true,(107223/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8]), ((-102793/500000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(102793/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10]), ((-11803/62500),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(11803/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8]), ((-112359/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,7),true,(112359/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-320479/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(320479/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor19 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor20 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-449/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hc := S.domain.quad_checked hs (q := (0,2,9,8)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor21 : Polynomial := [((907/1000),[12]), ((-750721/1000000),[2]), ((-249279/1000000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hbl : (1691/10000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (21903/25000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((35351/50000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (156279/1000000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor22 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-74613/100000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(74613/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor23 : Polynomial := [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5]), ((-60737/500000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,7),true,(60737/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]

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
   factor23_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(28699/62500)⟩, ⟨1,0,false,(207991/250000)⟩,
   ⟨1,1,true,(85981/500000)⟩, ⟨2,13,true,(11371/62500)⟩,
   ⟨3,3,true,(320499/500000)⟩, ⟨4,13,false,(481177/1000000)⟩,
   ⟨5,1,false,(533967/1000000)⟩, ⟨6,2,false,(108967/125000)⟩]

def state0 : Box := [((28699/62500),(207991/250000)), ((85981/500000),(533967/1000000)), ((130847/200000),(108967/125000)), ((320499/500000),(907/1000)), ((130847/200000),(21903/25000)), ((317391/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((1691/10000),(577869/1000000)), ((26853/125000),(675727/1000000)), ((57841/125000),(784961/1000000)), ((180299/500000),(717391/1000000)), ((813741/1000000),(1)), ((11371/62500),(481177/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,12,true,(51633/62500)⟩, ⟨7,4,true,(337891/500000)⟩,
   ⟨8,8,false,(28009/50000)⟩, ⟨9,8,true,(85981/500000)⟩,
   ⟨10,9,true,(233409/1000000)⟩, ⟨11,10,true,(240393/500000)⟩,
   ⟨12,9,false,(167567/250000)⟩, ⟨13,9,false,(167103/250000)⟩]

def state1 : Box := [((28699/62500),(207991/250000)), ((85981/500000),(533967/1000000)), ((130847/200000),(108967/125000)), ((320499/500000),(907/1000)), ((337891/500000),(21903/25000)), ((317391/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((85981/500000),(28009/50000)), ((233409/1000000),(167103/250000)), ((240393/500000),(784961/1000000)), ((180299/500000),(717391/1000000)), ((51633/62500),(1)), ((11371/62500),(481177/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨14,11,false,(702017/1000000)⟩, ⟨15,9,true,(118877/500000)⟩,
   ⟨16,8,false,(138547/250000)⟩, ⟨17,10,false,(390907/500000)⟩,
   ⟨18,5,true,(320499/500000)⟩, ⟨19,2,true,(337891/500000)⟩,
   ⟨19,4,false,(108967/125000)⟩, ⟨20,11,true,(95019/250000)⟩]

def state2 : Box := [((28699/62500),(207991/250000)), ((85981/500000),(533967/1000000)), ((337891/500000),(108967/125000)), ((320499/500000),(907/1000)), ((337891/500000),(108967/125000)), ((320499/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((85981/500000),(138547/250000)), ((118877/500000),(167103/250000)), ((240393/500000),(390907/500000)), ((95019/250000),(702017/1000000)), ((51633/62500),(1)), ((11371/62500),(481177/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨21,12,true,(834181/1000000)⟩, ⟨0,0,true,(95581/200000)⟩,
   ⟨1,0,false,(103229/125000)⟩, ⟨1,1,true,(11133/62500)⟩,
   ⟨1,5,true,(652073/1000000)⟩, ⟨2,13,true,(205603/1000000)⟩,
   ⟨3,3,true,(650029/1000000)⟩, ⟨5,1,false,(529583/1000000)⟩]

def state3 : Box := [((95581/200000),(103229/125000)), ((11133/62500),(529583/1000000)), ((337891/500000),(108967/125000)), ((650029/1000000),(907/1000)), ((337891/500000),(108967/125000)), ((652073/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((85981/500000),(138547/250000)), ((118877/500000),(167103/250000)), ((240393/500000),(390907/500000)), ((95019/250000),(702017/1000000)), ((834181/1000000),(1)), ((205603/1000000),(481177/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨6,2,false,(54213/62500)⟩, ⟨6,12,true,(851813/1000000)⟩,
   ⟨7,4,true,(340417/500000)⟩, ⟨22,4,true,(681419/1000000)⟩,
   ⟨8,8,false,(545339/1000000)⟩, ⟨9,8,true,(11133/62500)⟩,
   ⟨10,9,true,(65871/250000)⟩, ⟨11,10,true,(97441/200000)⟩]

def state4 : Box := [((95581/200000),(103229/125000)), ((11133/62500),(529583/1000000)), ((337891/500000),(54213/62500)), ((650029/1000000),(907/1000)), ((681419/1000000),(108967/125000)), ((652073/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11133/62500),(545339/1000000)), ((65871/250000),(167103/250000)), ((97441/200000),(390907/500000)), ((95019/250000),(702017/1000000)), ((851813/1000000),(1)), ((205603/1000000),(481177/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨12,9,false,(165119/250000)⟩, ⟨14,11,false,(700443/1000000)⟩,
   ⟨23,8,true,(22433/125000)⟩, ⟨17,10,false,(4859/6250)⟩,
   ⟨19,2,true,(681419/1000000)⟩, ⟨19,4,false,(54213/62500)⟩,
   ⟨20,11,true,(97361/250000)⟩, ⟨0,0,true,(30119/62500)⟩]

def state5 : Box := [((30119/62500),(103229/125000)), ((11133/62500),(529583/1000000)), ((681419/1000000),(54213/62500)), ((650029/1000000),(907/1000)), ((681419/1000000),(54213/62500)), ((652073/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((22433/125000),(545339/1000000)), ((65871/250000),(165119/250000)), ((97441/200000),(4859/6250)), ((97361/250000),(700443/1000000)), ((851813/1000000),(1)), ((205603/1000000),(481177/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨1,0,false,(824391/1000000)⟩, ⟨1,1,true,(179503/1000000)⟩,
   ⟨1,5,true,(657513/1000000)⟩, ⟨2,13,true,(13213/62500)⟩,
   ⟨3,3,true,(652157/1000000)⟩, ⟨5,1,false,(105051/200000)⟩,
   ⟨6,2,false,(866301/1000000)⟩, ⟨6,12,true,(858211/1000000)⟩]

def state6 : Box := [((30119/62500),(824391/1000000)), ((179503/1000000),(105051/200000)), ((681419/1000000),(866301/1000000)), ((652157/1000000),(907/1000)), ((681419/1000000),(54213/62500)), ((657513/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((22433/125000),(545339/1000000)), ((65871/250000),(165119/250000)), ((97441/200000),(4859/6250)), ((97361/250000),(700443/1000000)), ((858211/1000000),(1)), ((13213/62500),(481177/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨7,4,true,(341017/500000)⟩, ⟨22,4,true,(136707/200000)⟩,
   ⟨8,8,false,(108309/200000)⟩, ⟨9,8,true,(179503/1000000)⟩,
   ⟨10,9,true,(135723/500000)⟩, ⟨11,10,true,(122073/250000)⟩,
   ⟨12,9,false,(131571/200000)⟩, ⟨14,11,false,(699767/1000000)⟩]

def state7 : Box := [((30119/62500),(824391/1000000)), ((179503/1000000),(105051/200000)), ((681419/1000000),(866301/1000000)), ((652157/1000000),(907/1000)), ((136707/200000),(54213/62500)), ((657513/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((179503/1000000),(108309/200000)), ((135723/500000),(131571/200000)), ((122073/250000),(4859/6250)), ((97361/250000),(699767/1000000)), ((858211/1000000),(1)), ((13213/62500),(481177/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨23,8,true,(18289/100000)⟩, ⟨17,10,false,(193519/250000)⟩,
   ⟨19,2,true,(136707/200000)⟩, ⟨19,4,false,(866301/1000000)⟩,
   ⟨20,11,true,(393499/1000000)⟩]

def state8 : Box := [((30119/62500),(824391/1000000)), ((179503/1000000),(105051/200000)), ((136707/200000),(866301/1000000)), ((652157/1000000),(907/1000)), ((136707/200000),(866301/1000000)), ((657513/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((18289/100000),(108309/200000)), ((135723/500000),(131571/200000)), ((122073/250000),(193519/250000)), ((393499/1000000),(699767/1000000)), ((858211/1000000),(1)), ((13213/62500),(481177/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage1.Coordinates
