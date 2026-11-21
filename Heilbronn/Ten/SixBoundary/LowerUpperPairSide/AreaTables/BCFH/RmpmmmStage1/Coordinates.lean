module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight

/-! The coordinate refinements following BC_FH/rmpmmm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-209083/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(209083/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-200621/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(200621/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-347/500),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),false,(153/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((721/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((907/1000),[]), ((1),[3, 10])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5]), ((-89601/250000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),true,(89601/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3]), ((452817/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),false,(452817/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[8, 11]), ((1),[2, 11]), ((1),[9, 10]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor13 : Polynomial := [((1),[1]), ((-10571/100000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := S.contact_band_bounds (eLo := (606061/1000000)) (eHi := (806977/1000000))
    (bLo := (10571/100000)) (cHi := (54949/62500)) (hHi := (1))
    ⟨(by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh),(by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)⟩ (by decide +kernel)
  have hm := hb.1
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hm ⊢
  linarith only [hm]

def factor14 : Polynomial := [((806977/1000000),[12]), ((-266559464357/387941000000),[2]), ((-82578513/387941000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hbl : (21139/200000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (881577/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((387941/500000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (806977/1000000)) (kL := (119863/1000000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor15 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor16 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor21 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-14833/125000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(14833/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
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
  [⟨0,0,false,(716769/1000000)⟩, ⟨1,13,false,(298947/500000)⟩,
   ⟨2,13,false,(291323/500000)⟩, ⟨3,2,false,(216163/250000)⟩,
   ⟨3,12,true,(750881/1000000)⟩, ⟨4,4,true,(145769/250000)⟩,
   ⟨5,3,false,(803187/1000000)⟩, ⟨6,9,true,(15317/125000)⟩]

def state0 : Box := [((119863/1000000),(716769/1000000)), ((21139/200000),(328353/1000000)), ((22883/40000),(216163/250000)), ((606061/1000000),(803187/1000000)), ((145769/250000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176887/500000),(763437/1000000)), ((15317/125000),(489523/1000000)), ((123113/1000000),(763429/1000000)), ((699061/1000000),(907/1000)), ((750881/1000000),(1)), ((119863/1000000),(291323/500000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,10,false,(748049/1000000)⟩, ⟨8,10,true,(20253/125000)⟩,
   ⟨9,10,true,(273621/1000000)⟩, ⟨10,8,false,(186591/250000)⟩,
   ⟨11,8,true,(2237/6250)⟩, ⟨11,9,false,(235701/500000)⟩,
   ⟨12,2,true,(145769/250000)⟩, ⟨12,4,false,(216163/250000)⟩]

def state1 : Box := [((119863/1000000),(716769/1000000)), ((21139/200000),(328353/1000000)), ((145769/250000),(216163/250000)), ((606061/1000000),(803187/1000000)), ((145769/250000),(216163/250000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((2237/6250),(186591/250000)), ((15317/125000),(235701/500000)), ((273621/1000000),(748049/1000000)), ((699061/1000000),(907/1000)), ((750881/1000000),(1)), ((119863/1000000),(291323/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,1,true,(10571/100000)⟩, ⟨14,12,true,(95031/125000)⟩,
   ⟨15,1,false,(5081/15625)⟩, ⟨15,3,true,(606071/1000000)⟩,
   ⟨16,0,true,(122539/1000000)⟩, ⟨0,0,false,(714009/1000000)⟩,
   ⟨0,1,true,(105987/1000000)⟩, ⟨17,13,true,(122583/1000000)⟩]

def state2 : Box := [((122539/1000000),(714009/1000000)), ((105987/1000000),(5081/15625)), ((145769/250000),(216163/250000)), ((606071/1000000),(803187/1000000)), ((145769/250000),(216163/250000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((2237/6250),(186591/250000)), ((15317/125000),(235701/500000)), ((273621/1000000),(748049/1000000)), ((699061/1000000),(907/1000)), ((95031/125000),(1)), ((122583/1000000),(291323/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨2,13,false,(289391/500000)⟩, ⟨3,2,false,(863357/1000000)⟩,
   ⟨3,12,true,(152499/200000)⟩, ⟨4,4,true,(291961/500000)⟩,
   ⟨5,3,false,(802901/1000000)⟩, ⟨6,9,true,(122793/1000000)⟩,
   ⟨7,10,false,(186841/250000)⟩, ⟨9,10,true,(27383/100000)⟩]

def state3 : Box := [((122539/1000000),(714009/1000000)), ((105987/1000000),(5081/15625)), ((145769/250000),(863357/1000000)), ((606071/1000000),(802901/1000000)), ((291961/500000),(216163/250000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((2237/6250),(186591/250000)), ((122793/1000000),(235701/500000)), ((27383/100000),(186841/250000)), ((699061/1000000),(907/1000)), ((152499/200000),(1)), ((122583/1000000),(289391/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨10,8,false,(372559/500000)⟩, ⟨18,10,false,(745961/1000000)⟩,
   ⟨19,10,true,(279991/1000000)⟩, ⟨11,8,true,(22409/62500)⟩,
   ⟨11,9,false,(46997/100000)⟩, ⟨20,5,true,(606071/1000000)⟩,
   ⟨12,2,true,(291961/500000)⟩, ⟨12,4,false,(863357/1000000)⟩]

def state4 : Box := [((122539/1000000),(714009/1000000)), ((105987/1000000),(5081/15625)), ((291961/500000),(863357/1000000)), ((606071/1000000),(802901/1000000)), ((291961/500000),(863357/1000000)), ((606071/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((22409/62500),(372559/500000)), ((122793/1000000),(46997/100000)), ((279991/1000000),(745961/1000000)), ((699061/1000000),(907/1000)), ((152499/200000),(1)), ((122583/1000000),(289391/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨15,1,false,(324943/1000000)⟩, ⟨15,3,true,(606259/1000000)⟩,
   ⟨16,0,true,(122793/1000000)⟩, ⟨0,0,false,(178449/250000)⟩,
   ⟨0,1,true,(53009/500000)⟩, ⟨17,13,true,(61399/500000)⟩,
   ⟨2,13,false,(578489/1000000)⟩, ⟨3,2,false,(863257/1000000)⟩]

def state5 : Box := [((122793/1000000),(178449/250000)), ((53009/500000),(324943/1000000)), ((291961/500000),(863257/1000000)), ((606259/1000000),(802901/1000000)), ((291961/500000),(863357/1000000)), ((606071/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((22409/62500),(372559/500000)), ((122793/1000000),(46997/100000)), ((279991/1000000),(745961/1000000)), ((699061/1000000),(907/1000)), ((152499/200000),(1)), ((61399/500000),(578489/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨3,12,true,(190847/250000)⟩, ⟨4,4,true,(292037/500000)⟩,
   ⟨5,3,false,(802843/1000000)⟩, ⟨6,9,true,(61407/500000)⟩,
   ⟨10,8,false,(744839/1000000)⟩, ⟨18,10,false,(744771/1000000)⟩,
   ⟨21,8,false,(2327/3125)⟩, ⟨19,10,true,(280493/1000000)⟩]

def state6 : Box := [((122793/1000000),(178449/250000)), ((53009/500000),(324943/1000000)), ((291961/500000),(863257/1000000)), ((606259/1000000),(802843/1000000)), ((292037/500000),(863357/1000000)), ((606071/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((22409/62500),(2327/3125)), ((61407/500000),(46997/100000)), ((280493/1000000),(744771/1000000)), ((699061/1000000),(907/1000)), ((190847/250000),(1)), ((61399/500000),(578489/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨11,8,true,(89653/250000)⟩, ⟨11,9,false,(29343/62500)⟩,
   ⟨22,11,true,(699123/1000000)⟩, ⟨20,5,true,(606259/1000000)⟩,
   ⟨12,2,true,(292037/500000)⟩, ⟨12,4,false,(863257/1000000)⟩,
   ⟨15,1,false,(64979/200000)⟩, ⟨15,3,true,(15157/25000)⟩]

def state7 : Box := [((122793/1000000),(178449/250000)), ((53009/500000),(64979/200000)), ((292037/500000),(863257/1000000)), ((15157/25000),(802843/1000000)), ((292037/500000),(863257/1000000)), ((606259/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((89653/250000),(2327/3125)), ((61407/500000),(29343/62500)), ((280493/1000000),(744771/1000000)), ((699123/1000000),(907/1000)), ((190847/250000),(1)), ((61399/500000),(578489/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state7.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  exact refineBox_sound h6 hf cuts7_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmStage1.Coordinates
