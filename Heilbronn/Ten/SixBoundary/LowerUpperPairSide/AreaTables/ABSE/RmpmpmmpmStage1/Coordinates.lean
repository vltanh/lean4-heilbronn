module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_SE/rmpmpmmpm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12]), ((-197443/500000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,9),true,(197443/500000)⟩ : Endpoint) (by decide +kernel)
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

def factor2 : Polynomial := [((1),[2, 3]), ((-1),[0, 2]), ((1),[0]), ((-701709/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(701709/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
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

def factor5 : Polynomial := [((1),[2, 3]), ((-1),[1, 3]), ((-338789/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,3),true,(338789/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-320479/1000000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(320479/1000000)⟩ : Endpoint) (by decide +kernel)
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

def factor8 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((721/1000),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-17369/125000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(17369/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-279/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[10, 13]), ((1),[9, 10]), ((1),[8, 13]), ((1),[11, 12]), ((-1),[8, 11]), ((-1),[9, 12]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[8, 13]), ((-1),[0, 8]), ((-1),[9, 12]), ((1),[0, 12]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]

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
   factor17_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(297319/1000000)⟩, ⟨1,1,true,(2647/20000)⟩,
   ⟨2,3,true,(635761/1000000)⟩, ⟨3,4,true,(2647/20000)⟩,
   ⟨4,13,true,(124187/1000000)⟩, ⟨5,2,true,(505877/1000000)⟩,
   ⟨6,13,false,(134409/250000)⟩, ⟨7,12,true,(16527/20000)⟩]

def state0 : Box := [((297319/1000000),(7689/10000)), ((2647/20000),(201211/500000)), ((505877/1000000),(44061/50000)), ((635761/1000000),(907/1000)), ((2647/20000),(845889/1000000)), ((79249/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224741/1000000),(16091/25000)), ((1851/10000),(156111/250000)), ((114221/250000),(44061/50000)), ((11627/50000),(67581/100000)), ((16527/20000),(1)), ((124187/1000000),(134409/250000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨8,2,false,(440599/500000)⟩, ⟨9,4,false,(105531/125000)⟩,
   ⟨10,9,true,(92777/500000)⟩, ⟨11,8,false,(321797/500000)⟩,
   ⟨12,10,false,(440599/500000)⟩, ⟨13,11,true,(58291/250000)⟩,
   ⟨14,10,true,(228967/500000)⟩, ⟨14,11,false,(84453/125000)⟩]

def state1 : Box := [((297319/1000000),(7689/10000)), ((2647/20000),(201211/500000)), ((505877/1000000),(440599/500000)), ((635761/1000000),(907/1000)), ((2647/20000),(105531/125000)), ((79249/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((224741/1000000),(321797/500000)), ((92777/500000),(156111/250000)), ((228967/500000),(440599/500000)), ((58291/250000),(84453/125000)), ((16527/20000),(1)), ((124187/1000000),(134409/250000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨15,9,false,(311963/500000)⟩, ⟨16,8,true,(4507/20000)⟩,
   ⟨17,5,true,(635761/1000000)⟩, ⟨0,0,true,(59751/200000)⟩,
   ⟨1,1,true,(132621/1000000)⟩, ⟨2,3,true,(636079/1000000)⟩,
   ⟨3,4,true,(132621/1000000)⟩, ⟨4,13,true,(24847/200000)⟩]

def state2 : Box := [((59751/200000),(7689/10000)), ((132621/1000000),(201211/500000)), ((505877/1000000),(440599/500000)), ((636079/1000000),(907/1000)), ((132621/1000000),(105531/125000)), ((635761/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4507/20000),(321797/500000)), ((92777/500000),(311963/500000)), ((228967/500000),(440599/500000)), ((58291/250000),(84453/125000)), ((16527/20000),(1)), ((24847/200000),(134409/250000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨5,2,true,(126537/250000)⟩, ⟨6,13,false,(537521/1000000)⟩,
   ⟨7,12,true,(826621/1000000)⟩, ⟨9,4,false,(210981/250000)⟩,
   ⟨10,9,true,(185621/1000000)⟩, ⟨11,8,false,(160893/250000)⟩,
   ⟨13,11,true,(4671/20000)⟩, ⟨14,10,true,(57313/125000)⟩]

def state3 : Box := [((59751/200000),(7689/10000)), ((132621/1000000),(201211/500000)), ((126537/250000),(440599/500000)), ((636079/1000000),(907/1000)), ((132621/1000000),(210981/250000)), ((635761/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4507/20000),(160893/250000)), ((185621/1000000),(311963/500000)), ((57313/125000),(440599/500000)), ((4671/20000),(84453/125000)), ((826621/1000000),(1)), ((24847/200000),(537521/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨14,11,false,(21111/31250)⟩, ⟨15,9,false,(623759/1000000)⟩,
   ⟨16,8,true,(225621/1000000)⟩, ⟨17,5,true,(636079/1000000)⟩,
   ⟨0,0,true,(18677/62500)⟩, ⟨1,1,true,(26527/200000)⟩,
   ⟨2,3,true,(12723/20000)⟩, ⟨3,4,true,(26527/200000)⟩]

def state4 : Box := [((18677/62500),(7689/10000)), ((26527/200000),(201211/500000)), ((126537/250000),(440599/500000)), ((12723/20000),(907/1000)), ((26527/200000),(210981/250000)), ((636079/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225621/1000000),(160893/250000)), ((185621/1000000),(623759/1000000)), ((57313/125000),(440599/500000)), ((4671/20000),(21111/31250)), ((826621/1000000),(1)), ((24847/200000),(537521/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨5,2,true,(253081/500000)⟩, ⟨7,12,true,(165327/200000)⟩,
   ⟨9,4,false,(421939/500000)⟩, ⟨13,11,true,(29203/125000)⟩,
   ⟨14,10,true,(91717/200000)⟩, ⟨15,9,false,(623697/1000000)⟩,
   ⟨16,8,true,(45127/200000)⟩, ⟨17,5,true,(12723/20000)⟩]

def state5 : Box := [((18677/62500),(7689/10000)), ((26527/200000),(201211/500000)), ((253081/500000),(440599/500000)), ((12723/20000),(907/1000)), ((26527/200000),(421939/500000)), ((12723/20000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((45127/200000),(160893/250000)), ((185621/1000000),(623697/1000000)), ((91717/200000),(440599/500000)), ((29203/125000),(21111/31250)), ((165327/200000),(1)), ((24847/200000),(537521/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage1.Coordinates
