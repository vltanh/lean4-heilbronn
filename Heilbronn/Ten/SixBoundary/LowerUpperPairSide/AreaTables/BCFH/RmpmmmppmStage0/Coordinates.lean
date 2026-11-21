module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight

/-! The coordinate refinements following BC_FH/rmpmmmppm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-244383/500000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(244383/500000)⟩ : Endpoint) (by decide +kernel)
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

def factor2 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-62617/250000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(62617/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2]), ((-1),[1]), ((-1461/3125),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(1461/3125)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-81271/250000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(81271/250000)⟩ : Endpoint) (by decide +kernel)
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

def factor7 : Polynomial := [((-351437/500000),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(148563/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((721/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(721/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-351437/500000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(351437/500000)⟩ : Endpoint) (by decide +kernel)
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

def factor11 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-15581/125000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(15581/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-151383/500000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(151383/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-71691/500000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(71691/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-77629/500000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(77629/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor18 : Polynomial := [((787021/1000000),[12]), ((-121058957581/183361000000),[2]), ((-40302573/183361000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hbl : (127689/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (861133/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((183361/250000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (787021/1000000)) (kL := (63357/500000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor19 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor20 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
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

def factor22 : Polynomial := [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hb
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
  [⟨0,0,true,(64547/200000)⟩, ⟨1,0,false,(28051/40000)⟩,
   ⟨1,1,true,(137317/1000000)⟩, ⟨1,5,true,(31073/50000)⟩,
   ⟨2,13,false,(536553/1000000)⟩, ⟨3,13,true,(25697/200000)⟩,
   ⟨4,2,true,(604837/1000000)⟩, ⟨5,13,false,(25637/62500)⟩]

def state0 : Box := [((64547/200000),(28051/40000)), ((137317/1000000),(311323/1000000)), ((604837/1000000),(861133/1000000)), ((310671/500000),(787021/1000000)), ((603929/1000000),(861133/1000000)), ((31073/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((207547/500000),(724533/1000000)), ((152691/1000000),(691/1600)), ((75787/250000),(712583/1000000)), ((713529/1000000),(907/1000)), ((19581/25000),(1)), ((25697/200000),(25637/62500))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,2,false,(429389/500000)⟩, ⟨6,12,true,(196879/250000)⟩,
   ⟨7,4,true,(607863/1000000)⟩, ⟨8,3,false,(393017/500000)⟩,
   ⟨9,4,true,(60791/100000)⟩, ⟨10,3,false,(392601/500000)⟩,
   ⟨11,9,true,(172771/1000000)⟩, ⟨12,10,true,(340407/1000000)⟩]

def state1 : Box := [((64547/200000),(28051/40000)), ((137317/1000000),(311323/1000000)), ((604837/1000000),(429389/500000)), ((310671/500000),(392601/500000)), ((60791/100000),(861133/1000000)), ((31073/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((207547/500000),(724533/1000000)), ((172771/1000000),(691/1600)), ((340407/1000000),(712583/1000000)), ((713529/1000000),(907/1000)), ((196879/250000),(1)), ((25697/200000),(25637/62500))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,8,false,(358207/500000)⟩, ⟨14,10,false,(88207/125000)⟩,
   ⟨15,8,true,(445577/1000000)⟩, ⟨15,9,false,(419283/1000000)⟩,
   ⟨16,11,true,(89297/125000)⟩, ⟨17,2,true,(60791/100000)⟩,
   ⟨17,4,false,(429389/500000)⟩, ⟨18,12,true,(789247/1000000)⟩]

def state2 : Box := [((64547/200000),(28051/40000)), ((137317/1000000),(311323/1000000)), ((60791/100000),(429389/500000)), ((310671/500000),(392601/500000)), ((60791/100000),(429389/500000)), ((31073/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((445577/1000000),(358207/500000)), ((172771/1000000),(419283/1000000)), ((340407/1000000),(88207/125000)), ((89297/125000),(907/1000)), ((789247/1000000),(1)), ((25697/200000),(25637/62500))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,1,false,(309727/1000000)⟩, ⟨19,3,true,(628277/1000000)⟩,
   ⟨0,0,true,(40761/125000)⟩, ⟨1,0,false,(87467/125000)⟩,
   ⟨1,1,true,(69/500)⟩, ⟨1,5,true,(39147/62500)⟩,
   ⟨3,13,true,(129027/1000000)⟩, ⟨5,13,false,(16323/40000)⟩]

def state3 : Box := [((40761/125000),(87467/125000)), ((69/500),(309727/1000000)), ((60791/100000),(429389/500000)), ((628277/1000000),(392601/500000)), ((60791/100000),(429389/500000)), ((39147/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((445577/1000000),(358207/500000)), ((172771/1000000),(419283/1000000)), ((340407/1000000),(88207/125000)), ((89297/125000),(907/1000)), ((789247/1000000),(1)), ((129027/1000000),(16323/40000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨6,2,false,(85827/100000)⟩, ⟨6,12,true,(39539/50000)⟩,
   ⟨7,4,true,(610933/1000000)⟩, ⟨8,3,false,(782047/1000000)⟩,
   ⟨10,3,false,(195319/250000)⟩, ⟨11,9,true,(173057/1000000)⟩,
   ⟨12,10,true,(340943/1000000)⟩, ⟨20,11,false,(905707/1000000)⟩]

def state4 : Box := [((40761/125000),(87467/125000)), ((69/500),(309727/1000000)), ((60791/100000),(85827/100000)), ((628277/1000000),(195319/250000)), ((610933/1000000),(429389/500000)), ((39147/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((445577/1000000),(358207/500000)), ((173057/1000000),(419283/1000000)), ((340943/1000000),(88207/125000)), ((89297/125000),(905707/1000000)), ((39539/50000),(1)), ((129027/1000000),(16323/40000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨13,8,false,(715101/1000000)⟩, ⟨14,10,false,(703473/1000000)⟩,
   ⟨15,8,true,(447973/1000000)⟩, ⟨15,9,false,(415169/1000000)⟩,
   ⟨16,11,true,(90001/125000)⟩, ⟨21,5,true,(628277/1000000)⟩,
   ⟨17,2,true,(610933/1000000)⟩, ⟨17,4,false,(85827/100000)⟩]

def state5 : Box := [((40761/125000),(87467/125000)), ((69/500),(309727/1000000)), ((610933/1000000),(85827/100000)), ((628277/1000000),(195319/250000)), ((610933/1000000),(85827/100000)), ((628277/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((447973/1000000),(715101/1000000)), ((173057/1000000),(415169/1000000)), ((340943/1000000),(703473/1000000)), ((90001/125000),(905707/1000000)), ((39539/50000),(1)), ((129027/1000000),(16323/40000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨18,12,true,(791783/1000000)⟩, ⟨19,1,false,(153129/500000)⟩,
   ⟨19,3,true,(314387/500000)⟩, ⟨0,0,true,(330623/1000000)⟩,
   ⟨1,0,false,(139267/200000)⟩, ⟨1,1,true,(27787/200000)⟩,
   ⟨1,5,true,(39643/62500)⟩, ⟨3,13,true,(64643/500000)⟩]

def state6 : Box := [((330623/1000000),(139267/200000)), ((27787/200000),(153129/500000)), ((610933/1000000),(85827/100000)), ((314387/500000),(195319/250000)), ((610933/1000000),(85827/100000)), ((39643/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((447973/1000000),(715101/1000000)), ((173057/1000000),(415169/1000000)), ((340943/1000000),(703473/1000000)), ((90001/125000),(905707/1000000)), ((791783/1000000),(1)), ((64643/500000),(16323/40000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨5,13,false,(403739/1000000)⟩, ⟨6,2,false,(10717/12500)⟩,
   ⟨6,12,true,(49647/62500)⟩, ⟨7,4,true,(122333/200000)⟩,
   ⟨8,3,false,(388111/500000)⟩, ⟨9,4,true,(613801/1000000)⟩,
   ⟨10,3,false,(775559/1000000)⟩, ⟨11,9,true,(173501/1000000)⟩]

def state7 : Box := [((330623/1000000),(139267/200000)), ((27787/200000),(153129/500000)), ((610933/1000000),(10717/12500)), ((314387/500000),(775559/1000000)), ((613801/1000000),(85827/100000)), ((39643/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((447973/1000000),(715101/1000000)), ((173501/1000000),(415169/1000000)), ((340943/1000000),(703473/1000000)), ((90001/125000),(905707/1000000)), ((49647/62500),(1)), ((64643/500000),(403739/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨12,10,true,(171357/500000)⟩, ⟨20,11,false,(450957/500000)⟩,
   ⟨13,8,false,(178589/250000)⟩, ⟨14,10,false,(702923/1000000)⟩,
   ⟨22,10,true,(354109/1000000)⟩, ⟨15,8,true,(225739/500000)⟩,
   ⟨15,9,false,(16411/40000)⟩, ⟨16,11,true,(180853/250000)⟩]

def state8 : Box := [((330623/1000000),(139267/200000)), ((27787/200000),(153129/500000)), ((610933/1000000),(10717/12500)), ((314387/500000),(775559/1000000)), ((613801/1000000),(85827/100000)), ((39643/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225739/500000),(178589/250000)), ((173501/1000000),(16411/40000)), ((354109/1000000),(702923/1000000)), ((180853/250000),(450957/500000)), ((49647/62500),(1)), ((64643/500000),(403739/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨17,2,true,(613801/1000000)⟩, ⟨17,4,false,(10717/12500)⟩,
   ⟨19,1,false,(60229/200000)⟩, ⟨19,3,true,(629457/1000000)⟩]

def state9 : Box := [((330623/1000000),(139267/200000)), ((27787/200000),(60229/200000)), ((613801/1000000),(10717/12500)), ((629457/1000000),(775559/1000000)), ((613801/1000000),(10717/12500)), ((39643/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225739/500000),(178589/250000)), ((173501/1000000),(16411/40000)), ((354109/1000000),(702923/1000000)), ((180853/250000),(450957/500000)), ((49647/62500),(1)), ((64643/500000),(403739/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage0.Coordinates
