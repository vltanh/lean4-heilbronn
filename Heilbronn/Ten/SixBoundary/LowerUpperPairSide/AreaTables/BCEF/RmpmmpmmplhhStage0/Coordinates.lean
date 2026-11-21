module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following BC_EF/rmpmmpmmpLHH-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-311851/1000000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(311851/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((153/500),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((907/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((907/1000),[]), ((1),[3, 10])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-175273/500000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(175273/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor10 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor11 : Polynomial := [((1),[11]), ((-1),[9]), ((-20837/72848),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  obtain ⟨_,hah,_,_,hbc,_,_,_,_,_⟩ := S.anchors
  have hp := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(11537/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hp
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hp
  have hq := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hq
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hq
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hq
  have hu := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(4553/6250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hu
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hu
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
  have hd : ((20837/100000) : ℝ) ≤ (c-b)*(((X 2).2-(X 1).2)) := by nlinarith only [hp,hq]
  have hm : c-b ≤ ((4553/6250) : ℝ) := by linarith only [hu]
  have hx := distance_of_clearance (by norm_num : (0:ℝ) < (20837/100000)) (sub_pos.mpr hbc) hm hd
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hx ⊢
  linarith only [hx]

def factor12 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[8, 11]), ((1),[2, 11]), ((1),[9, 10]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]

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
   factor15_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,3,true,(689741/1000000)⟩, ⟨0,13,false,(55763/100000)⟩,
   ⟨1,12,true,(449419/500000)⟩, ⟨2,4,false,(268273/1000000)⟩,
   ⟨3,5,false,(493327/500000)⟩, ⟨4,11,false,(853111/1000000)⟩,
   ⟨5,8,true,(270071/500000)⟩, ⟨6,11,false,(170491/200000)⟩]

def state0 : Box := [((63829/500000),(697543/2000000)), ((1678/15625),(284933/1000000)), ((673943/1000000),(26121/31250)), ((689741/1000000),(907/1000)), ((1678/15625),(268273/1000000)), ((86199/125000),(493327/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270071/500000),(726869/1000000)), ((335539/1000000),(525277/1000000)), ((20689/40000),(26121/31250)), ((155307/250000),(170491/200000)), ((449419/500000),(1)), ((680741/2000000),(55763/100000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,9,true,(5243/15625)⟩, ⟨8,10,true,(541529/1000000)⟩,
   ⟨9,5,true,(689741/1000000)⟩, ⟨10,1,false,(268273/1000000)⟩,
   ⟨11,11,true,(124317/200000)⟩, ⟨12,1,true,(21653/200000)⟩,
   ⟨13,4,true,(21653/200000)⟩, ⟨0,3,true,(690083/1000000)⟩]

def state1 : Box := [((63829/500000),(697543/2000000)), ((21653/200000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((690083/1000000),(907/1000)), ((21653/200000),(268273/1000000)), ((689741/1000000),(493327/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270071/500000),(726869/1000000)), ((5243/15625),(525277/1000000)), ((541529/1000000),(26121/31250)), ((124317/200000),(170491/200000)), ((449419/500000),(1)), ((680741/2000000),(55763/100000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨0,13,false,(69661/125000)⟩, ⟨3,5,false,(986529/1000000)⟩,
   ⟨4,11,false,(212631/250000)⟩, ⟨14,8,false,(11352/15625)⟩,
   ⟨5,8,true,(108141/200000)⟩, ⟨5,9,false,(131139/250000)⟩,
   ⟨6,11,false,(425231/500000)⟩, ⟨7,9,true,(41959/125000)⟩]

def state2 : Box := [((63829/500000),(697543/2000000)), ((21653/200000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((690083/1000000),(907/1000)), ((21653/200000),(268273/1000000)), ((689741/1000000),(986529/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((108141/200000),(11352/15625)), ((41959/125000),(131139/250000)), ((541529/1000000),(26121/31250)), ((124317/200000),(425231/500000)), ((449419/500000),(1)), ((680741/2000000),(69661/125000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨8,10,true,(543401/1000000)⟩, ⟨9,5,true,(690083/1000000)⟩,
   ⟨11,11,true,(124341/200000)⟩, ⟨15,0,true,(15977/125000)⟩,
   ⟨12,1,true,(108301/1000000)⟩, ⟨13,4,true,(108301/1000000)⟩,
   ⟨0,3,true,(690097/1000000)⟩, ⟨0,13,false,(278637/500000)⟩]

def state3 : Box := [((15977/125000),(697543/2000000)), ((108301/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((690097/1000000),(907/1000)), ((108301/1000000),(268273/1000000)), ((690083/1000000),(986529/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((108141/200000),(11352/15625)), ((41959/125000),(131139/250000)), ((543401/1000000),(26121/31250)), ((124341/200000),(425231/500000)), ((449419/500000),(1)), ((680741/2000000),(278637/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨4,11,false,(425163/500000)⟩, ⟨14,8,false,(726503/1000000)⟩,
   ⟨5,8,true,(270423/500000)⟩, ⟨5,9,false,(104903/200000)⟩,
   ⟨6,11,false,(850313/1000000)⟩, ⟨7,9,true,(13431/40000)⟩,
   ⟨8,10,true,(135879/250000)⟩, ⟨9,5,true,(690097/1000000)⟩]

def state4 : Box := [((15977/125000),(697543/2000000)), ((108301/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((690097/1000000),(907/1000)), ((108301/1000000),(268273/1000000)), ((690097/1000000),(986529/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270423/500000),(726503/1000000)), ((13431/40000),(104903/200000)), ((135879/250000),(26121/31250)), ((124341/200000),(850313/1000000)), ((449419/500000),(1)), ((680741/2000000),(278637/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨11,11,true,(38863/62500)⟩]

def state5 : Box := [((15977/125000),(697543/2000000)), ((108301/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((690097/1000000),(907/1000)), ((108301/1000000),(268273/1000000)), ((690097/1000000),(986529/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270423/500000),(726503/1000000)), ((13431/40000),(104903/200000)), ((135879/250000),(26121/31250)), ((38863/62500),(850313/1000000)), ((449419/500000),(1)), ((680741/2000000),(278637/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state5.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  exact refineBox_sound h4 hf cuts5_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhStage0.Coordinates
