module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpmStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following EF_HA/rmmmpmpm-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpmStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0]), ((153/500),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),false,(153/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[1]), ((-1),[0, 1]), ((1),[0, 4]), ((-38893/125000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,4),true,(38893/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-146613/500000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(146613/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((153/500),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[5]), ((-1),[0]), ((-87923/250000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(87923/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((674151/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(674151/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((709963/1000000),[]), ((1),[3, 12])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,9),true,(290037/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((674151/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(325849/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((907/1000),[]), ((1),[3, 8])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-41423/250000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(41423/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8]), ((-285427/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,7),true,(285427/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1]), ((196473/500000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),false,(196473/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[4]), ((-1),[1])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hbf]

def factor19 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((551/1000),[]), ((-1),[11]), ((-1),[5, 10]), ((1),[3, 10])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hc := S.domain.quad_checked hs (q := (3,4,5,8)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor21 : Polynomial := [((-1),[8, 13]), ((1),[8]), ((1),[4, 13]), ((1),[9, 12]), ((-1),[4, 9]), ((-1),[12]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]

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
   factor21_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(35233/250000)⟩, ⟨0,2,true,(280579/500000)⟩,
   ⟨1,0,false,(129179/500000)⟩, ⟨1,1,false,(49241/100000)⟩,
   ⟨1,3,false,(895543/1000000)⟩, ⟨2,1,true,(116969/500000)⟩,
   ⟨3,13,false,(602317/1000000)⟩, ⟨4,4,false,(49241/100000)⟩]

def state0 : Box := [((35233/250000),(129179/500000)), ((116969/500000),(49241/100000)), ((280579/500000),(878637/1000000)), ((476157/1000000),(895543/1000000)), ((109373/500000),(49241/100000)), ((465953/1000000),(981679/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((410293/1000000),(907/1000)), ((550683/1000000),(907/1000)), ((5649/40000),(43977/100000)), ((162371/500000),(149787/200000)), ((71/100),(1)), ((28141/200000),(602317/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,5,true,(30789/62500)⟩, ⟨6,13,true,(144253/1000000)⟩,
   ⟨7,2,false,(876213/1000000)⟩, ⟨7,12,true,(735693/1000000)⟩,
   ⟨8,3,false,(816111/1000000)⟩, ⟨9,13,false,(253539/500000)⟩,
   ⟨10,5,false,(54139/62500)⟩, ⟨11,9,false,(112691/125000)⟩]

def state1 : Box := [((35233/250000),(129179/500000)), ((116969/500000),(49241/100000)), ((280579/500000),(876213/1000000)), ((476157/1000000),(816111/1000000)), ((109373/500000),(49241/100000)), ((30789/62500),(54139/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((410293/1000000),(907/1000)), ((550683/1000000),(112691/125000)), ((5649/40000),(43977/100000)), ((162371/500000),(149787/200000)), ((735693/1000000),(1)), ((144253/1000000),(253539/500000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨12,11,true,(176983/500000)⟩, ⟨13,8,true,(436587/1000000)⟩,
   ⟨14,10,true,(38399/250000)⟩, ⟨15,9,true,(8917/15625)⟩,
   ⟨16,10,false,(39941/100000)⟩, ⟨17,8,false,(221339/250000)⟩,
   ⟨18,4,true,(116969/500000)⟩, ⟨19,3,true,(607/1250)⟩]

def state2 : Box := [((35233/250000),(129179/500000)), ((116969/500000),(49241/100000)), ((280579/500000),(876213/1000000)), ((607/1250),(816111/1000000)), ((116969/500000),(49241/100000)), ((30789/62500),(54139/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((436587/1000000),(221339/250000)), ((8917/15625),(112691/125000)), ((38399/250000),(39941/100000)), ((176983/500000),(149787/200000)), ((735693/1000000),(1)), ((144253/1000000),(253539/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨20,11,false,(679961/1000000)⟩, ⟨0,0,true,(144797/1000000)⟩,
   ⟨0,2,true,(593903/1000000)⟩, ⟨1,0,false,(50231/200000)⟩,
   ⟨1,1,false,(47301/100000)⟩, ⟨2,1,true,(250349/1000000)⟩,
   ⟨4,4,false,(47301/100000)⟩, ⟨5,5,true,(496489/1000000)⟩]

def state3 : Box := [((144797/1000000),(50231/200000)), ((250349/1000000),(47301/100000)), ((593903/1000000),(876213/1000000)), ((607/1250),(816111/1000000)), ((116969/500000),(47301/100000)), ((496489/1000000),(54139/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((436587/1000000),(221339/250000)), ((8917/15625),(112691/125000)), ((38399/250000),(39941/100000)), ((176983/500000),(679961/1000000)), ((735693/1000000),(1)), ((144253/1000000),(253539/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨6,13,true,(74297/500000)⟩, ⟨7,2,false,(430339/500000)⟩,
   ⟨7,12,true,(390899/500000)⟩, ⟨8,3,false,(795633/1000000)⟩,
   ⟨9,13,false,(475237/1000000)⟩, ⟨10,5,false,(843389/1000000)⟩,
   ⟨11,9,false,(859079/1000000)⟩, ⟨12,11,true,(181417/500000)⟩]

def state4 : Box := [((144797/1000000),(50231/200000)), ((250349/1000000),(47301/100000)), ((593903/1000000),(430339/500000)), ((607/1250),(795633/1000000)), ((116969/500000),(47301/100000)), ((496489/1000000),(843389/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((436587/1000000),(221339/250000)), ((8917/15625),(859079/1000000)), ((38399/250000),(39941/100000)), ((181417/500000),(679961/1000000)), ((390899/500000),(1)), ((74297/500000),(475237/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨13,8,true,(225127/500000)⟩, ⟨14,10,true,(159079/1000000)⟩,
   ⟨15,9,true,(72481/125000)⟩, ⟨16,10,false,(38001/100000)⟩,
   ⟨17,8,false,(216489/250000)⟩, ⟨18,4,true,(250349/1000000)⟩,
   ⟨19,3,true,(49623/100000)⟩, ⟨20,11,false,(41249/62500)⟩]

def state5 : Box := [((144797/1000000),(50231/200000)), ((250349/1000000),(47301/100000)), ((593903/1000000),(430339/500000)), ((49623/100000),(795633/1000000)), ((250349/1000000),(47301/100000)), ((496489/1000000),(843389/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225127/500000),(216489/250000)), ((72481/125000),(859079/1000000)), ((159079/1000000),(38001/100000)), ((181417/500000),(41249/62500)), ((390899/500000),(1)), ((74297/500000),(475237/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨0,0,true,(19047/125000)⟩, ⟨0,2,true,(310319/500000)⟩,
   ⟨1,0,false,(30309/125000)⟩, ⟨1,1,false,(111693/250000)⟩,
   ⟨1,3,false,(11969/15625)⟩, ⟨2,1,true,(259333/1000000)⟩,
   ⟨3,13,false,(47279/100000)⟩, ⟨4,4,false,(111693/250000)⟩]

def state6 : Box := [((19047/125000),(30309/125000)), ((259333/1000000),(111693/250000)), ((310319/500000),(430339/500000)), ((49623/100000),(11969/15625)), ((250349/1000000),(111693/250000)), ((496489/1000000),(843389/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225127/500000),(216489/250000)), ((72481/125000),(859079/1000000)), ((159079/1000000),(38001/100000)), ((181417/500000),(41249/62500)), ((390899/500000),(1)), ((74297/500000),(47279/100000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨5,5,true,(126017/250000)⟩, ⟨6,13,true,(154653/1000000)⟩,
   ⟨7,2,false,(847881/1000000)⟩, ⟨7,12,true,(163727/200000)⟩,
   ⟨9,13,false,(435729/1000000)⟩, ⟨10,5,false,(204459/250000)⟩,
   ⟨11,9,false,(103803/125000)⟩, ⟨12,11,true,(372767/1000000)⟩]

def state7 : Box := [((19047/125000),(30309/125000)), ((259333/1000000),(111693/250000)), ((310319/500000),(847881/1000000)), ((49623/100000),(11969/15625)), ((250349/1000000),(111693/250000)), ((126017/250000),(204459/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225127/500000),(216489/250000)), ((72481/125000),(103803/125000)), ((159079/1000000),(38001/100000)), ((372767/1000000),(41249/62500)), ((163727/200000),(1)), ((154653/1000000),(435729/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨13,8,true,(462993/1000000)⟩, ⟨14,10,true,(165827/1000000)⟩,
   ⟨15,9,true,(14757/25000)⟩, ⟨16,10,false,(88443/250000)⟩,
   ⟨21,8,true,(11859/25000)⟩, ⟨17,8,false,(419859/500000)⟩,
   ⟨18,4,true,(259333/1000000)⟩, ⟨19,3,true,(502249/1000000)⟩]

def state8 : Box := [((19047/125000),(30309/125000)), ((259333/1000000),(111693/250000)), ((310319/500000),(847881/1000000)), ((502249/1000000),(11969/15625)), ((259333/1000000),(111693/250000)), ((126017/250000),(204459/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11859/25000),(419859/500000)), ((14757/25000),(103803/125000)), ((165827/1000000),(88443/250000)), ((372767/1000000),(41249/62500)), ((163727/200000),(1)), ((154653/1000000),(435729/1000000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨20,11,false,(639663/1000000)⟩]

def state9 : Box := [((19047/125000),(30309/125000)), ((259333/1000000),(111693/250000)), ((310319/500000),(847881/1000000)), ((502249/1000000),(11969/15625)), ((259333/1000000),(111693/250000)), ((126017/250000),(204459/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11859/25000),(419859/500000)), ((14757/25000),(103803/125000)), ((165827/1000000),(88443/250000)), ((372767/1000000),(639663/1000000)), ((163727/200000),(1)), ((154653/1000000),(435729/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpmStage0.Coordinates
