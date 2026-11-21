module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_FH/rmppmppmpmHLp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12]), ((-41377/125000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),true,(41377/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-447447/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(447447/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-107259/250000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(107259/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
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

def factor4 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-347/500),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[6, 13]), ((-1),[3, 6]), ((-1),[13]), ((-1),[7, 12]), ((1),[7]), ((1),[3, 12]), ((-79601/250000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,6,9),true,(79601/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-68339/500000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(68339/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[8, 11]), ((-1),[5, 8]), ((-1),[9, 10]), ((1),[5, 10]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-47503/250000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(47503/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[2, 7]), ((-1),[0, 2]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[6, 9]), ((-1),[0, 6]), ((-1),[7, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor15 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-449/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hc := S.domain.quad_checked hs (q := (0,2,9,7)) (ps := [6]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor16 : Polynomial := [((907/1000),[12]), ((-724483/1000000),[2]), ((-275517/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hbl : (74899/500000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (435821/500000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((180461/250000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (907/1000)) (kL := (182517/1000000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor17 : Polynomial := [((1),[2, 3]), ((-1),[0, 2]), ((1),[0]), ((-347/500),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,3),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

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
  [⟨0,13,true,(46009/250000)⟩, ⟨1,13,false,(459553/1000000)⟩,
   ⟨2,0,false,(142741/250000)⟩, ⟨2,5,true,(808203/1000000)⟩,
   ⟨3,2,false,(871363/1000000)⟩, ⟨3,12,true,(819101/1000000)⟩,
   ⟨4,4,true,(651909/1000000)⟩, ⟨5,6,false,(279793/500000)⟩]

def state0 : Box := [((379167/1000000),(142741/250000)), ((74899/500000),(201211/500000)), ((128883/200000),(871363/1000000)), ((708227/1000000),(907/1000)), ((651909/1000000),(435821/500000)), ((808203/1000000),(1)), ((209879/1000000),(279793/500000)), ((38627/200000),(46831/100000)), ((620947/1000000),(389321/500000)), ((393313/1000000),(280821/500000)), ((34353/200000),(70551/200000)), ((88821/125000),(89103/100000)), ((819101/1000000),(1)), ((46009/250000),(459553/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,6,true,(27519/125000)⟩, ⟨7,11,true,(361139/500000)⟩,
   ⟨8,10,true,(96931/500000)⟩, ⟨9,8,true,(77627/125000)⟩,
   ⟨9,9,false,(561469/1000000)⟩, ⟨10,8,false,(19463/25000)⟩,
   ⟨11,11,false,(888971/1000000)⟩, ⟨12,7,true,(194229/1000000)⟩]

def state1 : Box := [((379167/1000000),(142741/250000)), ((74899/500000),(201211/500000)), ((128883/200000),(871363/1000000)), ((708227/1000000),(907/1000)), ((651909/1000000),(435821/500000)), ((808203/1000000),(1)), ((27519/125000),(279793/500000)), ((194229/1000000),(46831/100000)), ((77627/125000),(19463/25000)), ((393313/1000000),(561469/1000000)), ((96931/500000),(70551/200000)), ((361139/500000),(888971/1000000)), ((819101/1000000),(1)), ((46009/250000),(459553/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,7,false,(224411/500000)⟩, ⟨14,2,true,(651909/1000000)⟩,
   ⟨14,4,false,(871363/1000000)⟩, ⟨15,9,true,(40001/100000)⟩,
   ⟨16,12,true,(824491/1000000)⟩, ⟨0,13,true,(101447/500000)⟩,
   ⟨17,3,true,(712163/1000000)⟩, ⟨3,2,false,(433959/500000)⟩]

def state2 : Box := [((379167/1000000),(142741/250000)), ((74899/500000),(201211/500000)), ((651909/1000000),(433959/500000)), ((712163/1000000),(907/1000)), ((651909/1000000),(871363/1000000)), ((808203/1000000),(1)), ((27519/125000),(279793/500000)), ((194229/1000000),(224411/500000)), ((77627/125000),(19463/25000)), ((40001/100000),(561469/1000000)), ((96931/500000),(70551/200000)), ((361139/500000),(888971/1000000)), ((824491/1000000),(1)), ((101447/500000),(459553/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨3,12,true,(104039/125000)⟩, ⟨4,4,true,(652727/1000000)⟩,
   ⟨5,6,false,(54779/100000)⟩, ⟨7,11,true,(181523/250000)⟩,
   ⟨8,10,true,(24361/125000)⟩, ⟨9,8,true,(313647/500000)⟩,
   ⟨9,9,false,(561339/1000000)⟩, ⟨10,8,false,(194213/250000)⟩]

def state3 : Box := [((379167/1000000),(142741/250000)), ((74899/500000),(201211/500000)), ((651909/1000000),(433959/500000)), ((712163/1000000),(907/1000)), ((652727/1000000),(871363/1000000)), ((808203/1000000),(1)), ((27519/125000),(54779/100000)), ((194229/1000000),(224411/500000)), ((313647/500000),(194213/250000)), ((40001/100000),(561339/1000000)), ((24361/125000),(70551/200000)), ((181523/250000),(888971/1000000)), ((104039/125000),(1)), ((101447/500000),(459553/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨11,11,false,(222219/250000)⟩, ⟨12,7,true,(12701/62500)⟩,
   ⟨13,7,false,(448523/1000000)⟩, ⟨14,2,true,(652727/1000000)⟩,
   ⟨14,4,false,(433959/500000)⟩, ⟨15,9,true,(403313/1000000)⟩,
   ⟨0,13,true,(40671/200000)⟩, ⟨17,3,true,(712723/1000000)⟩]

def state4 : Box := [((379167/1000000),(142741/250000)), ((74899/500000),(201211/500000)), ((652727/1000000),(433959/500000)), ((712723/1000000),(907/1000)), ((652727/1000000),(433959/500000)), ((808203/1000000),(1)), ((27519/125000),(54779/100000)), ((12701/62500),(448523/1000000)), ((313647/500000),(194213/250000)), ((403313/1000000),(561339/1000000)), ((24361/125000),(70551/200000)), ((181523/250000),(222219/250000)), ((104039/125000),(1)), ((40671/200000),(459553/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨3,2,false,(108479/125000)⟩, ⟨3,12,true,(833123/1000000)⟩,
   ⟨4,4,true,(652747/1000000)⟩, ⟨5,6,false,(273747/500000)⟩,
   ⟨7,11,true,(728771/1000000)⟩, ⟨8,10,true,(38987/200000)⟩,
   ⟨9,8,true,(63039/100000)⟩, ⟨9,9,false,(559559/1000000)⟩]

def state5 : Box := [((379167/1000000),(142741/250000)), ((74899/500000),(201211/500000)), ((652727/1000000),(108479/125000)), ((712723/1000000),(907/1000)), ((652747/1000000),(433959/500000)), ((808203/1000000),(1)), ((27519/125000),(273747/500000)), ((12701/62500),(448523/1000000)), ((63039/100000),(194213/250000)), ((403313/1000000),(559559/1000000)), ((38987/200000),(70551/200000)), ((728771/1000000),(222219/250000)), ((833123/1000000),(1)), ((40671/200000),(459553/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨10,8,false,(774881/1000000)⟩, ⟨12,7,true,(25451/125000)⟩,
   ⟨13,7,false,(223853/500000)⟩, ⟨14,2,true,(652747/1000000)⟩,
   ⟨14,4,false,(108479/125000)⟩, ⟨15,9,true,(202051/500000)⟩]

def state6 : Box := [((379167/1000000),(142741/250000)), ((74899/500000),(201211/500000)), ((652747/1000000),(108479/125000)), ((712723/1000000),(907/1000)), ((652747/1000000),(108479/125000)), ((808203/1000000),(1)), ((27519/125000),(273747/500000)), ((25451/125000),(223853/500000)), ((63039/100000),(774881/1000000)), ((202051/500000),(559559/1000000)), ((38987/200000),(70551/200000)), ((728771/1000000),(222219/250000)), ((833123/1000000),(1)), ((40671/200000),(459553/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage1.Coordinates
