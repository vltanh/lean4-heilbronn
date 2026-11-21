module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_FH/rmppmppmpmLHpmp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage1.Coordinates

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

def factor1 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-347/500),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-347/500),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 5]), ((-1),[1, 5]), ((-498299/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,5),true,(498299/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5]), ((-423511/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(423511/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((907/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(907/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[8, 11]), ((-1),[2, 11]), ((-1),[9, 10]), ((1),[2, 9]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[8, 13]), ((-1),[7, 8]), ((-1),[6, 13]), ((-1),[9, 12]), ((1),[6, 9]), ((1),[7, 12]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (6,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12]), ((-29451/62500),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,6,9),true,(29451/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12]), ((-537283/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(537283/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-36819/100000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(36819/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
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

def factor19 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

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
  [⟨0,0,true,(124071/1000000)⟩, ⟨0,1,false,(36449/100000)⟩,
   ⟨1,0,false,(47249/250000)⟩, ⟨1,2,true,(792301/1000000)⟩,
   ⟨1,5,true,(37403/40000)⟩, ⟨2,4,true,(792301/1000000)⟩,
   ⟨3,1,false,(35743/100000)⟩, ⟨4,2,false,(427677/500000)⟩]

def state0 : Box := [((124071/1000000),(47249/250000)), ((26541/250000),(35743/100000)), ((792301/1000000),(427677/500000)), ((141259/200000),(451167/500000)), ((792301/1000000),(855729/1000000)), ((37403/40000),(1)), ((23867/200000),(25447/100000)), ((594787/1000000),(751937/1000000)), ((601581/1000000),(381449/500000)), ((149223/500000),(97851/200000)), ((679461/2000000),(492863/1000000)), ((689239/1000000),(43691/50000)), ((954689/1000000),(1)), ((64847/250000),(455669/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨4,3,true,(707151/1000000)⟩, ⟨4,12,true,(14923/15625)⟩,
   ⟨4,13,false,(454571/1000000)⟩, ⟨5,13,true,(136193/500000)⟩,
   ⟨6,3,false,(902253/1000000)⟩, ⟨7,6,false,(253601/1000000)⟩,
   ⟨7,7,false,(375879/500000)⟩, ⟨8,8,true,(75747/125000)⟩]

def state1 : Box := [((124071/1000000),(47249/250000)), ((26541/250000),(35743/100000)), ((792301/1000000),(427677/500000)), ((707151/1000000),(902253/1000000)), ((792301/1000000),(855729/1000000)), ((37403/40000),(1)), ((23867/200000),(253601/1000000)), ((594787/1000000),(375879/500000)), ((75747/125000),(381449/500000)), ((149223/500000),(97851/200000)), ((679461/2000000),(492863/1000000)), ((689239/1000000),(43691/50000)), ((14923/15625),(1)), ((136193/500000),(454571/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨9,8,false,(381269/500000)⟩, ⟨10,11,false,(873793/1000000)⟩,
   ⟨11,9,true,(153473/500000)⟩, ⟨12,11,true,(69047/100000)⟩,
   ⟨13,6,true,(59677/500000)⟩, ⟨14,9,false,(243429/500000)⟩,
   ⟨15,7,true,(153247/250000)⟩, ⟨16,11,true,(711741/1000000)⟩]

def state2 : Box := [((124071/1000000),(47249/250000)), ((26541/250000),(35743/100000)), ((792301/1000000),(427677/500000)), ((707151/1000000),(902253/1000000)), ((792301/1000000),(855729/1000000)), ((37403/40000),(1)), ((59677/500000),(253601/1000000)), ((153247/250000),(375879/500000)), ((75747/125000),(381269/500000)), ((153473/500000),(243429/500000)), ((679461/2000000),(492863/1000000)), ((711741/1000000),(873793/1000000)), ((14923/15625),(1)), ((136193/500000),(454571/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨17,10,false,(121873/250000)⟩, ⟨18,4,false,(427677/500000)⟩,
   ⟨0,0,true,(62067/500000)⟩, ⟨19,1,true,(5309/50000)⟩,
   ⟨1,0,false,(188641/1000000)⟩, ⟨1,2,true,(396179/500000)⟩,
   ⟨1,5,true,(935493/1000000)⟩, ⟨2,4,true,(396179/500000)⟩]

def state3 : Box := [((62067/500000),(188641/1000000)), ((5309/50000),(35743/100000)), ((396179/500000),(427677/500000)), ((707151/1000000),(902253/1000000)), ((396179/500000),(427677/500000)), ((935493/1000000),(1)), ((59677/500000),(253601/1000000)), ((153247/250000),(375879/500000)), ((75747/125000),(381269/500000)), ((153473/500000),(243429/500000)), ((679461/2000000),(121873/250000)), ((711741/1000000),(873793/1000000)), ((14923/15625),(1)), ((136193/500000),(454571/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨3,1,false,(71411/200000)⟩, ⟨4,2,false,(17047/20000)⟩,
   ⟨4,3,true,(45017/62500)⟩, ⟨4,12,true,(958119/1000000)⟩,
   ⟨4,13,false,(454367/1000000)⟩, ⟨5,13,true,(136219/500000)⟩,
   ⟨6,3,false,(180413/200000)⟩, ⟨7,6,false,(23687/100000)⟩]

def state4 : Box := [((62067/500000),(188641/1000000)), ((5309/50000),(71411/200000)), ((396179/500000),(17047/20000)), ((45017/62500),(180413/200000)), ((396179/500000),(427677/500000)), ((935493/1000000),(1)), ((59677/500000),(23687/100000)), ((153247/250000),(375879/500000)), ((75747/125000),(381269/500000)), ((153473/500000),(243429/500000)), ((679461/2000000),(121873/250000)), ((711741/1000000),(873793/1000000)), ((958119/1000000),(1)), ((136219/500000),(454367/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨7,7,false,(750861/1000000)⟩, ⟨8,8,true,(613409/1000000)⟩,
   ⟨9,8,false,(760813/1000000)⟩, ⟨10,11,false,(873729/1000000)⟩,
   ⟨11,9,true,(61621/200000)⟩, ⟨13,6,true,(119453/1000000)⟩,
   ⟨14,9,false,(482701/1000000)⟩, ⟨15,7,true,(122613/200000)⟩]

def state5 : Box := [((62067/500000),(188641/1000000)), ((5309/50000),(71411/200000)), ((396179/500000),(17047/20000)), ((45017/62500),(180413/200000)), ((396179/500000),(427677/500000)), ((935493/1000000),(1)), ((119453/1000000),(23687/100000)), ((122613/200000),(750861/1000000)), ((613409/1000000),(760813/1000000)), ((61621/200000),(482701/1000000)), ((679461/2000000),(121873/250000)), ((711741/1000000),(873729/1000000)), ((958119/1000000),(1)), ((136219/500000),(454367/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨16,11,true,(3559/5000)⟩, ⟨17,10,false,(97357/200000)⟩,
   ⟨18,4,false,(17047/20000)⟩, ⟨0,0,true,(31159/250000)⟩,
   ⟨19,1,true,(106241/1000000)⟩, ⟨1,0,false,(185781/1000000)⟩,
   ⟨1,2,true,(792813/1000000)⟩, ⟨1,5,true,(187771/200000)⟩]

def state6 : Box := [((31159/250000),(185781/1000000)), ((106241/1000000),(71411/200000)), ((792813/1000000),(17047/20000)), ((45017/62500),(180413/200000)), ((396179/500000),(17047/20000)), ((187771/200000),(1)), ((119453/1000000),(23687/100000)), ((122613/200000),(750861/1000000)), ((613409/1000000),(760813/1000000)), ((61621/200000),(482701/1000000)), ((679461/2000000),(97357/200000)), ((3559/5000),(873729/1000000)), ((958119/1000000),(1)), ((136219/500000),(454367/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨2,4,true,(792813/1000000)⟩, ⟨3,1,false,(354051/1000000)⟩,
   ⟨4,2,false,(426147/500000)⟩, ⟨4,3,true,(721307/1000000)⟩,
   ⟨4,12,true,(958483/1000000)⟩, ⟨4,13,false,(113299/250000)⟩,
   ⟨5,13,true,(34107/125000)⟩, ⟨6,3,false,(22537/25000)⟩]

def state7 : Box := [((31159/250000),(185781/1000000)), ((106241/1000000),(354051/1000000)), ((792813/1000000),(426147/500000)), ((721307/1000000),(22537/25000)), ((792813/1000000),(17047/20000)), ((187771/200000),(1)), ((119453/1000000),(23687/100000)), ((122613/200000),(750861/1000000)), ((613409/1000000),(760813/1000000)), ((61621/200000),(482701/1000000)), ((679461/2000000),(97357/200000)), ((3559/5000),(873729/1000000)), ((958483/1000000),(1)), ((34107/125000),(113299/250000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨7,6,false,(236783/1000000)⟩, ⟨7,7,false,(750729/1000000)⟩,
   ⟨8,8,true,(616213/1000000)⟩, ⟨9,8,false,(379661/500000)⟩,
   ⟨10,11,false,(87353/100000)⟩, ⟨11,9,true,(308971/1000000)⟩,
   ⟨13,6,true,(59741/500000)⟩, ⟨14,9,false,(1503/3125)⟩]

def state8 : Box := [((31159/250000),(185781/1000000)), ((106241/1000000),(354051/1000000)), ((792813/1000000),(426147/500000)), ((721307/1000000),(22537/25000)), ((792813/1000000),(17047/20000)), ((187771/200000),(1)), ((59741/500000),(236783/1000000)), ((122613/200000),(750729/1000000)), ((616213/1000000),(379661/500000)), ((308971/1000000),(1503/3125)), ((679461/2000000),(97357/200000)), ((3559/5000),(87353/100000)), ((958483/1000000),(1)), ((34107/125000),(113299/250000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨15,7,true,(613561/1000000)⟩, ⟨16,11,true,(712273/1000000)⟩,
   ⟨17,10,false,(484153/1000000)⟩, ⟨18,4,false,(426147/500000)⟩]

def state9 : Box := [((31159/250000),(185781/1000000)), ((106241/1000000),(354051/1000000)), ((792813/1000000),(426147/500000)), ((721307/1000000),(22537/25000)), ((792813/1000000),(426147/500000)), ((187771/200000),(1)), ((59741/500000),(236783/1000000)), ((613561/1000000),(750729/1000000)), ((616213/1000000),(379661/500000)), ((308971/1000000),(1503/3125)), ((679461/2000000),(484153/1000000)), ((712273/1000000),(87353/100000)), ((958483/1000000),(1)), ((34107/125000),(113299/250000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage1.Coordinates
