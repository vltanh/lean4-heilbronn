module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AxisDirections

/-! The coordinate refinements following CS_FH/rmmmmppmm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12]), ((-172333/500000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,9),true,(172333/500000)⟩ : Endpoint) (by decide +kernel)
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

def factor2 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-306683/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(306683/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2]), ((-1),[1]), ((-179531/500000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(179531/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-279/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1]), ((-347/500),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((42639/62500),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(19861/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-46711/500000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(46711/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-71141/250000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(71141/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[8, 13]), ((1),[1, 13]), ((1),[9, 12]), ((-1),[1, 9]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-19207/62500),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(19207/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11]), ((-19207/62500),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,8,9),true,(19207/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor17 : Polynomial := [((173/25000),[10]), ((-173/25000),[8]), ((1),[11]), ((-1),[9]), ((-93/500),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hcross := crossing_of_signs hs (u := 2) (v := 5) (by decide)
    (by intro i; fin_cases i <;> decide +kernel)
  have harea0 := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea0
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at harea0
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea0
  have harea1 := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at harea1
  rw [← signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)] at harea1
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at harea1
  have hprojx : projectedGap (hull a h b c e f X) 2 5 .x false (0) := S.projection_order (by decide +kernel)
  have hdirx := S.axis_gap hcross .x (by norm_num) hprojx
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdirx
  have hsignx : ((X 2).1-(X 1).1) ≤ 0 := by linarith only [hdirx]
  have hboundx00 : (607571/1000000) ≤ h := (by have hh := (hbox 5).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hboundx01 : (X 3).2 ≤ (600651/1000000) := (by have hh := (hbox 13).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hlowerx : (173/25000) ≤ (h-(X 3).2) := by linarith only [hboundx00, hboundx01]
  have htx := mul_le_mul_of_nonpos_right hlowerx hsignx
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  obtain ⟨hj,hk,_⟩ := S.right_location
  obtain ⟨hx,hx1,hy,hy1⟩ := S.free_open 3
  have hSide := (S.side_gaps (by have hh := (hbox 1).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) (by have hh := (hbox 2).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).2.2.1
  have hprojy : projectedGap (hull a h b c e f X) 2 5 .y true (93000/535729) := by
    norm_num [projectedGap,Axis.coordinate,hull,hullLabel,cloud,max_def,min_def]
    split_ifs <;> linarith only [ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc,hj,hk,hx,hx1,hy,hy1,hSide]
  have hdiry := S.axis_gap hcross .y (by norm_num) hprojy
  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdiry
  have hsigny : 0 ≤ ((X 2).2-(X 1).2) := by linarith only [hdiry,mul_nonneg (by norm_num : (0:ℝ) ≤ (93000/535729)) (abs_nonneg ((X 2).1-(X 1).1))]
  have hboundy10 : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have huppery : ((X 3).1-0) ≤ (1) := by linarith only [hboundy10]
  have hty := mul_le_mul_of_nonneg_right huppery hsigny
  norm_num [IntervalCertificate.Polynomial.eval,physical] at htx hty ⊢
  nlinarith only [harea0,harea1,htx,hty]

def factor18 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]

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
   factor19_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(4307/25000)⟩, ⟨1,1,true,(28089/250000)⟩,
   ⟨2,13,false,(600317/1000000)⟩, ⟨3,4,true,(28089/250000)⟩,
   ⟨4,13,true,(120901/1000000)⟩, ⟨5,2,true,(235709/500000)⟩,
   ⟨6,13,false,(118537/200000)⟩, ⟨7,12,true,(201589/250000)⟩]

def state0 : Box := [((4307/25000),(7689/10000)), ((28089/250000),(201211/500000)), ((235709/500000),(881577/1000000)), ((607571/1000000),(907/1000)), ((28089/250000),(413619/500000)), ((607571/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((206271/500000),(855381/1000000)), ((4809/40000),(292319/500000)), ((39739/200000),(337849/500000)), ((304799/1000000),(384607/500000)), ((201589/250000),(1)), ((120901/1000000),(118537/200000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨8,4,false,(51149/62500)⟩, ⟨9,9,true,(2429/20000)⟩,
   ⟨10,10,false,(134453/200000)⟩, ⟨11,11,false,(38437/50000)⟩,
   ⟨12,10,true,(51339/250000)⟩, ⟨13,9,true,(72829/500000)⟩,
   ⟨14,8,true,(104917/250000)⟩, ⟨15,11,true,(31881/100000)⟩]

def state1 : Box := [((4307/25000),(7689/10000)), ((28089/250000),(201211/500000)), ((235709/500000),(881577/1000000)), ((607571/1000000),(907/1000)), ((28089/250000),(51149/62500)), ((607571/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((104917/250000),(855381/1000000)), ((72829/500000),(292319/500000)), ((51339/250000),(134453/200000)), ((31881/100000),(38437/50000)), ((201589/250000),(1)), ((120901/1000000),(118537/200000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨16,3,true,(610609/1000000)⟩, ⟨17,9,false,(73061/125000)⟩,
   ⟨17,11,true,(32991/100000)⟩, ⟨0,0,true,(44411/250000)⟩,
   ⟨1,1,true,(113089/1000000)⟩, ⟨3,4,true,(113089/1000000)⟩,
   ⟨4,13,true,(15127/125000)⟩, ⟨5,2,true,(472151/1000000)⟩]

def state2 : Box := [((44411/250000),(7689/10000)), ((113089/1000000),(201211/500000)), ((472151/1000000),(881577/1000000)), ((610609/1000000),(907/1000)), ((113089/1000000),(51149/62500)), ((607571/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((104917/250000),(855381/1000000)), ((72829/500000),(73061/125000)), ((51339/250000),(134453/200000)), ((32991/100000),(38437/50000)), ((201589/250000),(1)), ((15127/125000),(118537/200000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨6,13,false,(296213/500000)⟩, ⟨7,12,true,(807089/1000000)⟩,
   ⟨8,4,false,(81619/100000)⟩, ⟨18,8,false,(213839/250000)⟩,
   ⟨10,10,false,(335333/500000)⟩, ⟨11,11,false,(768519/1000000)⟩,
   ⟨12,10,true,(206089/1000000)⟩, ⟨13,9,true,(146689/1000000)⟩]

def state3 : Box := [((44411/250000),(7689/10000)), ((113089/1000000),(201211/500000)), ((472151/1000000),(881577/1000000)), ((610609/1000000),(907/1000)), ((113089/1000000),(81619/100000)), ((607571/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((104917/250000),(213839/250000)), ((146689/1000000),(73061/125000)), ((206089/1000000),(335333/500000)), ((32991/100000),(768519/1000000)), ((807089/1000000),(1)), ((15127/125000),(296213/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨14,8,true,(420401/1000000)⟩, ⟨19,5,true,(610609/1000000)⟩,
   ⟨16,3,true,(305557/500000)⟩, ⟨17,9,false,(584251/1000000)⟩,
   ⟨17,11,true,(330957/1000000)⟩, ⟨0,0,true,(177819/1000000)⟩,
   ⟨1,1,true,(113113/1000000)⟩, ⟨3,4,true,(113113/1000000)⟩]

def state4 : Box := [((177819/1000000),(7689/10000)), ((113113/1000000),(201211/500000)), ((472151/1000000),(881577/1000000)), ((305557/500000),(907/1000)), ((113113/1000000),(81619/100000)), ((610609/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((420401/1000000),(213839/250000)), ((146689/1000000),(584251/1000000)), ((206089/1000000),(335333/500000)), ((330957/1000000),(768519/1000000)), ((807089/1000000),(1)), ((15127/125000),(296213/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨5,2,true,(18887/40000)⟩, ⟨7,12,true,(807113/1000000)⟩,
   ⟨8,4,false,(81589/100000)⟩, ⟨18,8,false,(34213/40000)⟩,
   ⟨10,10,false,(134061/200000)⟩, ⟨11,11,false,(76847/100000)⟩,
   ⟨12,10,true,(206113/1000000)⟩, ⟨13,9,true,(14679/100000)⟩]

def state5 : Box := [((177819/1000000),(7689/10000)), ((113113/1000000),(201211/500000)), ((18887/40000),(881577/1000000)), ((305557/500000),(907/1000)), ((113113/1000000),(81589/100000)), ((610609/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((420401/1000000),(34213/40000)), ((14679/100000),(584251/1000000)), ((206113/1000000),(134061/200000)), ((330957/1000000),(76847/100000)), ((807113/1000000),(1)), ((15127/125000),(296213/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨14,8,true,(16817/40000)⟩, ⟨19,5,true,(305557/500000)⟩,
   ⟨16,3,true,(61113/100000)⟩, ⟨17,9,false,(2921/5000)⟩,
   ⟨17,11,true,(16553/50000)⟩]

def state6 : Box := [((177819/1000000),(7689/10000)), ((113113/1000000),(201211/500000)), ((18887/40000),(881577/1000000)), ((61113/100000),(907/1000)), ((113113/1000000),(81589/100000)), ((305557/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((16817/40000),(34213/40000)), ((14679/100000),(2921/5000)), ((206113/1000000),(134061/200000)), ((16553/50000),(76847/100000)), ((807113/1000000),(1)), ((15127/125000),(296213/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state6.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  exact refineBox_sound h5 hf cuts6_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmStage0.Coordinates
