module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_FH/rpmpmmp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage0.Coordinates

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

def factor1 : Polynomial := [((1),[2, 5]), ((-1),[0, 2]), ((-44817/125000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,5),true,(44817/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-317449/500000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(317449/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-44817/125000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(44817/125000)⟩ : Endpoint) (by decide +kernel)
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

def factor5 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2]), ((-377531/1000000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(377531/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3]), ((70611/100000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,5),false,(70611/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2]), ((634117/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(634117/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((70611/100000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(29389/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-279/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(279/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-172591/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(172591/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12]), ((-9601/62500),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,9),true,(9601/62500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[11]), ((1),[5, 10]), ((-1),[5]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((-1),[8, 11]), ((1),[3, 8]), ((1),[11]), ((1),[9, 10]), ((-1),[9]), ((-1),[3, 10]), ((-132193/1000000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(132193/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hb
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
  [⟨0,0,true,(30873/250000)⟩, ⟨1,2,true,(8181/20000)⟩,
   ⟨2,0,false,(182551/500000)⟩, ⟨2,5,true,(75839/100000)⟩,
   ⟨2,12,true,(724349/1000000)⟩, ⟨3,4,true,(8181/20000)⟩,
   ⟨4,13,true,(30873/250000)⟩, ⟨5,2,false,(858693/1000000)⟩]

def state0 : Box := [((30873/250000),(182551/500000)), ((106093/1000000),(65509/125000)), ((8181/20000),(858693/1000000)), ((8323/20000),(78163/100000)), ((8181/20000),(809809/1000000)), ((75839/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((120109/250000),(907/1000)), ((89213/250000),(28299/40000)), ((175251/1000000),(617801/1000000)), ((305193/500000),(907/1000)), ((724349/1000000),(1)), ((30873/250000),(602831/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,12,true,(786581/1000000)⟩, ⟨7,3,false,(697507/1000000)⟩,
   ⟨8,4,false,(35291/50000)⟩, ⟨9,3,false,(684321/1000000)⟩,
   ⟨10,8,false,(89467/100000)⟩, ⟨10,13,false,(128709/250000)⟩,
   ⟨11,9,false,(669361/1000000)⟩, ⟨12,11,false,(447973/500000)⟩]

def state1 : Box := [((30873/250000),(182551/500000)), ((106093/1000000),(65509/125000)), ((8181/20000),(858693/1000000)), ((8323/20000),(684321/1000000)), ((8181/20000),(35291/50000)), ((75839/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((120109/250000),(89467/100000)), ((89213/250000),(669361/1000000)), ((175251/1000000),(617801/1000000)), ((305193/500000),(447973/500000)), ((786581/1000000),(1)), ((30873/250000),(128709/250000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,10,true,(196907/1000000)⟩, ⟨14,8,false,(175161/200000)⟩,
   ⟨15,9,true,(71419/200000)⟩, ⟨16,10,false,(515927/1000000)⟩,
   ⟨17,8,true,(10041/20000)⟩, ⟨18,11,true,(674819/1000000)⟩,
   ⟨19,9,false,(10366/15625)⟩, ⟨20,1,false,(114099/250000)⟩]

def state2 : Box := [((30873/250000),(182551/500000)), ((106093/1000000),(114099/250000)), ((8181/20000),(858693/1000000)), ((8323/20000),(684321/1000000)), ((8181/20000),(35291/50000)), ((75839/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((10041/20000),(175161/200000)), ((71419/200000),(10366/15625)), ((196907/1000000),(515927/1000000)), ((674819/1000000),(447973/500000)), ((786581/1000000),(1)), ((30873/250000),(128709/250000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨0,0,true,(123571/1000000)⟩, ⟨21,1,true,(1658/15625)⟩,
   ⟨1,2,true,(409087/1000000)⟩, ⟨2,5,true,(758469/1000000)⟩,
   ⟨3,4,true,(409087/1000000)⟩, ⟨4,13,true,(61787/500000)⟩,
   ⟨5,2,false,(16683/20000)⟩, ⟨6,12,true,(393309/500000)⟩]

def state3 : Box := [((123571/1000000),(182551/500000)), ((1658/15625),(114099/250000)), ((409087/1000000),(16683/20000)), ((8323/20000),(684321/1000000)), ((409087/1000000),(35291/50000)), ((758469/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((10041/20000),(175161/200000)), ((71419/200000),(10366/15625)), ((196907/1000000),(515927/1000000)), ((674819/1000000),(447973/500000)), ((393309/500000),(1)), ((61787/500000),(128709/250000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨8,4,false,(705777/1000000)⟩, ⟨9,3,false,(684283/1000000)⟩,
   ⟨10,8,false,(862477/1000000)⟩, ⟨10,13,false,(248759/500000)⟩,
   ⟨11,9,false,(658317/1000000)⟩, ⟨12,11,false,(868231/1000000)⟩,
   ⟨13,10,true,(7877/40000)⟩, ⟨22,9,false,(633733/1000000)⟩]

def state4 : Box := [((123571/1000000),(182551/500000)), ((1658/15625),(114099/250000)), ((409087/1000000),(16683/20000)), ((8323/20000),(684283/1000000)), ((409087/1000000),(705777/1000000)), ((758469/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((10041/20000),(862477/1000000)), ((71419/200000),(633733/1000000)), ((7877/40000),(515927/1000000)), ((674819/1000000),(868231/1000000)), ((393309/500000),(1)), ((61787/500000),(248759/500000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨14,8,false,(429711/500000)⟩, ⟨15,9,true,(18173/50000)⟩,
   ⟨16,10,false,(493553/1000000)⟩, ⟨17,8,true,(502087/1000000)⟩,
   ⟨18,11,true,(170629/250000)⟩, ⟨20,1,false,(228183/500000)⟩,
   ⟨0,0,true,(6387/50000)⟩, ⟨21,1,true,(106619/1000000)⟩]

def state5 : Box := [((6387/50000),(182551/500000)), ((106619/1000000),(228183/500000)), ((409087/1000000),(16683/20000)), ((8323/20000),(684283/1000000)), ((409087/1000000),(705777/1000000)), ((758469/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((502087/1000000),(429711/500000)), ((18173/50000),(633733/1000000)), ((7877/40000),(493553/1000000)), ((170629/250000),(868231/1000000)), ((393309/500000),(1)), ((61787/500000),(248759/500000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨1,2,true,(205521/500000)⟩, ⟨2,5,true,(381319/500000)⟩,
   ⟨3,4,true,(205521/500000)⟩, ⟨4,13,true,(127829/1000000)⟩,
   ⟨5,2,false,(832871/1000000)⟩, ⟨6,2,false,(12997/15625)⟩,
   ⟨6,12,true,(788573/1000000)⟩, ⟨8,4,false,(703547/1000000)⟩]

def state6 : Box := [((6387/50000),(182551/500000)), ((106619/1000000),(228183/500000)), ((205521/500000),(12997/15625)), ((8323/20000),(684283/1000000)), ((205521/500000),(703547/1000000)), ((381319/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((502087/1000000),(429711/500000)), ((18173/50000),(633733/1000000)), ((7877/40000),(493553/1000000)), ((170629/250000),(868231/1000000)), ((788573/1000000),(1)), ((127829/1000000),(248759/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨9,3,false,(682291/1000000)⟩, ⟨10,8,false,(418499/500000)⟩,
   ⟨10,13,false,(61939/125000)⟩, ⟨12,11,false,(867813/1000000)⟩,
   ⟨13,10,true,(98933/500000)⟩, ⟨22,9,false,(12653/20000)⟩,
   ⟨15,9,true,(182773/500000)⟩, ⟨16,10,false,(490309/1000000)⟩]

def state7 : Box := [((6387/50000),(182551/500000)), ((106619/1000000),(228183/500000)), ((205521/500000),(12997/15625)), ((8323/20000),(682291/1000000)), ((205521/500000),(703547/1000000)), ((381319/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((502087/1000000),(418499/500000)), ((182773/500000),(12653/20000)), ((98933/500000),(490309/1000000)), ((170629/250000),(867813/1000000)), ((788573/1000000),(1)), ((127829/1000000),(61939/125000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨17,8,true,(252021/500000)⟩, ⟨18,11,true,(685751/1000000)⟩,
   ⟨20,1,false,(454779/1000000)⟩, ⟨20,3,true,(83279/200000)⟩]

def state8 : Box := [((6387/50000),(182551/500000)), ((106619/1000000),(454779/1000000)), ((205521/500000),(12997/15625)), ((83279/200000),(682291/1000000)), ((205521/500000),(703547/1000000)), ((381319/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((252021/500000),(418499/500000)), ((182773/500000),(12653/20000)), ((98933/500000),(490309/1000000)), ((685751/1000000),(867813/1000000)), ((788573/1000000),(1)), ((127829/1000000),(61939/125000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmpStage0.Coordinates
