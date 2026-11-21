module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following BC_EF/rmpppmmpm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-53511/250000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(53511/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[2]), ((-1),[1]), ((-78063/250000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(78063/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((60151/200000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(139849/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor4 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((691509/1000000),[]), ((1),[3, 12])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(308491/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-144019/500000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(144019/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-31563/250000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(31563/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-37501/250000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(37501/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[12]), ((-71/100),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := S.right_abscissa
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[11]), ((-1),[9]), ((-195039/775882),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  obtain ⟨_,hah,_,_,hbc,_,_,_,_,_⟩ := S.anchors
  have hp := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hp
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hp
  have hq := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(102039/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hq
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hq
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hq
  have hu := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(387941/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hu
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hu
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
  have hd : ((195039/1000000) : ℝ) ≤ (c-b)*(((X 2).2-(X 1).2)) := by nlinarith only [hp,hq]
  have hm : c-b ≤ ((387941/500000) : ℝ) := by linarith only [hu]
  have hx := distance_of_clearance (by norm_num : (0:ℝ) < (195039/1000000)) (sub_pos.mpr hbc) hm hd
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hx ⊢
  linarith only [hx]

def factor13 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]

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
   factor13_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,13,false,(173239/250000)⟩, ⟨1,1,false,(22773/40000)⟩,
   ⟨1,2,true,(417947/1000000)⟩, ⟨2,4,false,(574629/1000000)⟩,
   ⟨3,12,true,(597403/1000000)⟩, ⟨4,13,false,(603917/1000000)⟩,
   ⟨5,1,false,(112801/200000)⟩, ⟨5,2,true,(423267/1000000)⟩]

def state0 : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(112801/200000)), ((423267/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(574629/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11329/50000),(7533/10000)), ((119863/1000000),(667273/1000000)), ((30113/125000),(907/1000)), ((35959/100000),(907/1000)), ((597403/1000000),(1)), ((119863/1000000),(603917/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,11,true,(371239/1000000)⟩, ⟨6,8,true,(231947/1000000)⟩,
   ⟨7,10,true,(255699/1000000)⟩, ⟨8,8,false,(375893/500000)⟩,
   ⟨9,11,true,(101793/200000)⟩, ⟨10,10,true,(65829/250000)⟩,
   ⟨11,12,true,(71/100)⟩, ⟨12,9,false,(655623/1000000)⟩]

def state1 : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(112801/200000)), ((423267/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(574629/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((231947/1000000),(375893/500000)), ((119863/1000000),(655623/1000000)), ((65829/250000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(603917/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,0,false,(208777/250000)⟩, ⟨4,13,false,(592207/1000000)⟩,
   ⟨10,10,true,(137607/500000)⟩]

def state2 : Box := [((119863/1000000),(208777/250000)), ((21139/200000),(112801/200000)), ((423267/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(574629/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((231947/1000000),(375893/500000)), ((119863/1000000),(655623/1000000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(592207/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state2.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  exact refineBox_sound h1 hf cuts2_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage0.Coordinates
