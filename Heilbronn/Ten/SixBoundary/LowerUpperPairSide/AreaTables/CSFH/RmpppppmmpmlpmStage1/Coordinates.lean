module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_FH/rmpppppmmpmLpm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpmStage1.Coordinates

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

def factor1 : Polynomial := [((1),[1, 3]), ((-1),[0, 1]), ((1),[0]), ((-170377/500000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(170377/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12]), ((-347/500),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((596813/1000000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(403187/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor6 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-347/500),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-347/500),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),false,(153/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-180207/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(180207/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-39953/100000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(39953/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-43689/250000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(43689/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5]), ((79279/200000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,8),false,(79279/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-18581/100000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(18581/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12]), ((-347/500),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6]), ((-330767/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,6),true,(330767/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-327201/1000000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(327201/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor22 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor23 : Polynomial := [((-1),[6, 11]), ((1),[7, 10]), ((-1),[2, 7]), ((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-449/1000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor23.eval phys := by
  unfold factor23
  have hc := S.domain.quad_checked hs (q := (2,9,8,6)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]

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
   factor22_nonneg S hbox hs,
   factor23_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(122599/1000000)⟩, ⟨0,1,false,(129591/250000)⟩,
   ⟨1,1,true,(66271/500000)⟩, ⟨2,13,false,(393037/1000000)⟩,
   ⟨3,3,false,(410931/500000)⟩, ⟨4,13,true,(125637/1000000)⟩,
   ⟨5,2,false,(866423/1000000)⟩, ⟨6,4,true,(169829/250000)⟩]

def state0 : Box := [((122599/1000000),(262411/1000000)), ((66271/500000),(129591/250000)), ((678163/1000000),(866423/1000000)), ((548781/1000000),(410931/500000)), ((169829/250000),(872769/1000000)), ((230381/250000),(1)), ((179553/1000000),(528599/1000000)), ((11639/40000),(648139/1000000)), ((427033/1000000),(194997/250000)), ((107387/500000),(76611/125000)), ((247/1250),(139903/250000)), ((407733/500000),(17561/20000)), ((91731/100000),(1)), ((125637/1000000),(393037/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,3,true,(274773/500000)⟩, ⟨8,6,true,(205387/1000000)⟩,
   ⟨9,6,false,(130329/250000)⟩, ⟨10,8,true,(113839/250000)⟩,
   ⟨11,10,true,(99587/500000)⟩, ⟨12,10,false,(13907/25000)⟩,
   ⟨13,10,true,(201973/1000000)⟩, ⟨14,9,false,(605777/1000000)⟩]

def state1 : Box := [((122599/1000000),(262411/1000000)), ((66271/500000),(129591/250000)), ((678163/1000000),(866423/1000000)), ((274773/500000),(410931/500000)), ((169829/250000),(872769/1000000)), ((230381/250000),(1)), ((205387/1000000),(130329/250000)), ((11639/40000),(648139/1000000)), ((113839/250000),(194997/250000)), ((107387/500000),(605777/1000000)), ((201973/1000000),(13907/25000)), ((407733/500000),(17561/20000)), ((91731/100000),(1)), ((125637/1000000),(393037/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨15,8,false,(194317/250000)⟩, ⟨16,5,true,(58149/62500)⟩,
   ⟨16,10,false,(256919/500000)⟩, ⟨16,11,false,(871021/1000000)⟩,
   ⟨17,9,true,(108491/500000)⟩, ⟨18,0,false,(231331/1000000)⟩,
   ⟨18,11,true,(204303/250000)⟩, ⟨18,12,true,(116013/125000)⟩]

def state2 : Box := [((122599/1000000),(231331/1000000)), ((66271/500000),(129591/250000)), ((678163/1000000),(866423/1000000)), ((274773/500000),(410931/500000)), ((169829/250000),(872769/1000000)), ((58149/62500),(1)), ((205387/1000000),(130329/250000)), ((11639/40000),(648139/1000000)), ((113839/250000),(194317/250000)), ((108491/500000),(605777/1000000)), ((201973/1000000),(256919/500000)), ((204303/250000),(871021/1000000)), ((116013/125000),(1)), ((125637/1000000),(393037/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨18,13,false,(392051/1000000)⟩, ⟨19,7,false,(316323/500000)⟩,
   ⟨20,9,false,(591683/1000000)⟩, ⟨21,7,true,(37911/125000)⟩,
   ⟨22,2,true,(169829/250000)⟩, ⟨22,4,false,(866423/1000000)⟩,
   ⟨0,0,true,(126723/1000000)⟩, ⟨0,1,false,(232201/500000)⟩]

def state3 : Box := [((126723/1000000),(231331/1000000)), ((66271/500000),(232201/500000)), ((169829/250000),(866423/1000000)), ((274773/500000),(410931/500000)), ((169829/250000),(866423/1000000)), ((58149/62500),(1)), ((205387/1000000),(130329/250000)), ((37911/125000),(316323/500000)), ((113839/250000),(194317/250000)), ((108491/500000),(591683/1000000)), ((201973/1000000),(256919/500000)), ((204303/250000),(871021/1000000)), ((116013/125000),(1)), ((125637/1000000),(392051/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨1,1,true,(37059/200000)⟩, ⟨2,13,false,(48829/125000)⟩,
   ⟨3,3,false,(102341/125000)⟩, ⟨4,13,true,(68269/500000)⟩,
   ⟨5,2,false,(34547/40000)⟩, ⟨6,4,true,(85163/125000)⟩,
   ⟨7,3,true,(550861/1000000)⟩, ⟨8,6,true,(206357/1000000)⟩]

def state4 : Box := [((126723/1000000),(231331/1000000)), ((37059/200000),(232201/500000)), ((169829/250000),(34547/40000)), ((550861/1000000),(102341/125000)), ((85163/125000),(866423/1000000)), ((58149/62500),(1)), ((206357/1000000),(130329/250000)), ((37911/125000),(316323/500000)), ((113839/250000),(194317/250000)), ((108491/500000),(591683/1000000)), ((201973/1000000),(256919/500000)), ((204303/250000),(871021/1000000)), ((116013/125000),(1)), ((68269/500000),(48829/125000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨9,6,false,(508733/1000000)⟩, ⟨10,8,true,(228753/500000)⟩,
   ⟨13,10,true,(209709/1000000)⟩, ⟨15,8,false,(772301/1000000)⟩,
   ⟨16,3,true,(142961/250000)⟩, ⟨16,5,true,(934487/1000000)⟩,
   ⟨16,10,false,(247661/500000)⟩, ⟨16,11,false,(434493/500000)⟩]

def state5 : Box := [((126723/1000000),(231331/1000000)), ((37059/200000),(232201/500000)), ((169829/250000),(34547/40000)), ((142961/250000),(102341/125000)), ((85163/125000),(866423/1000000)), ((934487/1000000),(1)), ((206357/1000000),(508733/1000000)), ((37911/125000),(316323/500000)), ((228753/500000),(772301/1000000)), ((108491/500000),(591683/1000000)), ((209709/1000000),(247661/500000)), ((204303/250000),(434493/500000)), ((116013/125000),(1)), ((68269/500000),(48829/125000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨17,9,true,(224213/1000000)⟩, ⟨18,0,false,(106361/500000)⟩,
   ⟨18,11,true,(822781/1000000)⟩, ⟨18,12,true,(937751/1000000)⟩,
   ⟨18,13,false,(178433/500000)⟩, ⟨19,7,false,(631827/1000000)⟩,
   ⟨20,9,false,(294933/500000)⟩, ⟨21,7,true,(38947/125000)⟩]

def state6 : Box := [((126723/1000000),(106361/500000)), ((37059/200000),(232201/500000)), ((169829/250000),(34547/40000)), ((142961/250000),(102341/125000)), ((85163/125000),(866423/1000000)), ((934487/1000000),(1)), ((206357/1000000),(508733/1000000)), ((38947/125000),(631827/1000000)), ((228753/500000),(772301/1000000)), ((224213/1000000),(294933/500000)), ((209709/1000000),(247661/500000)), ((822781/1000000),(434493/500000)), ((937751/1000000),(1)), ((68269/500000),(178433/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨22,2,true,(85163/125000)⟩, ⟨22,4,false,(34547/40000)⟩,
   ⟨0,0,true,(137091/1000000)⟩, ⟨0,1,false,(85297/200000)⟩,
   ⟨1,1,true,(211271/1000000)⟩, ⟨3,3,false,(811859/1000000)⟩,
   ⟨4,13,true,(142549/1000000)⟩, ⟨5,2,false,(861051/1000000)⟩]

def state7 : Box := [((137091/1000000),(106361/500000)), ((211271/1000000),(85297/200000)), ((85163/125000),(861051/1000000)), ((142961/250000),(811859/1000000)), ((85163/125000),(34547/40000)), ((934487/1000000),(1)), ((206357/1000000),(508733/1000000)), ((38947/125000),(631827/1000000)), ((228753/500000),(772301/1000000)), ((224213/1000000),(294933/500000)), ((209709/1000000),(247661/500000)), ((822781/1000000),(434493/500000)), ((937751/1000000),(1)), ((142549/1000000),(178433/500000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨6,4,true,(42643/62500)⟩, ⟨8,6,true,(52209/250000)⟩,
   ⟨9,6,false,(499769/1000000)⟩, ⟨10,8,true,(463003/1000000)⟩,
   ⟨13,10,true,(213489/1000000)⟩, ⟨14,9,false,(582437/1000000)⟩,
   ⟨15,8,false,(38479/50000)⟩, ⟨16,3,true,(605511/1000000)⟩]

def state8 : Box := [((137091/1000000),(106361/500000)), ((211271/1000000),(85297/200000)), ((85163/125000),(861051/1000000)), ((605511/1000000),(811859/1000000)), ((42643/62500),(34547/40000)), ((934487/1000000),(1)), ((52209/250000),(499769/1000000)), ((38947/125000),(631827/1000000)), ((463003/1000000),(38479/50000)), ((224213/1000000),(582437/1000000)), ((213489/1000000),(247661/500000)), ((822781/1000000),(434493/500000)), ((937751/1000000),(1)), ((142549/1000000),(178433/500000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨16,5,true,(943989/1000000)⟩, ⟨16,10,false,(223819/500000)⟩,
   ⟨16,11,false,(433417/500000)⟩, ⟨17,9,true,(116309/500000)⟩,
   ⟨18,0,false,(98689/500000)⟩, ⟨18,11,true,(13004/15625)⟩,
   ⟨18,12,true,(119077/125000)⟩, ⟨18,13,false,(60903/200000)⟩]

def state9 : Box := [((137091/1000000),(98689/500000)), ((211271/1000000),(85297/200000)), ((85163/125000),(861051/1000000)), ((605511/1000000),(811859/1000000)), ((42643/62500),(34547/40000)), ((943989/1000000),(1)), ((52209/250000),(499769/1000000)), ((38947/125000),(631827/1000000)), ((463003/1000000),(38479/50000)), ((116309/500000),(582437/1000000)), ((213489/1000000),(223819/500000)), ((13004/15625),(433417/500000)), ((119077/125000),(1)), ((142549/1000000),(60903/200000))]

theorem cuts9_checked : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut :=
  [⟨19,7,false,(629943/1000000)⟩, ⟨21,7,true,(327913/1000000)⟩,
   ⟨22,2,true,(42643/62500)⟩, ⟨22,4,false,(861051/1000000)⟩,
   ⟨23,6,false,(47569/100000)⟩]

def state10 : Box := [((137091/1000000),(98689/500000)), ((211271/1000000),(85297/200000)), ((42643/62500),(861051/1000000)), ((605511/1000000),(811859/1000000)), ((42643/62500),(861051/1000000)), ((943989/1000000),(1)), ((52209/250000),(47569/100000)), ((327913/1000000),(629943/1000000)), ((463003/1000000),(38479/50000)), ((116309/500000),(582437/1000000)), ((213489/1000000),(223819/500000)), ((13004/15625),(433417/500000)), ((119077/125000),(1)), ((142549/1000000),(60903/200000))]

theorem cuts10_checked : refineBox factors state9 cuts10 = some state10 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state10.Holds phys := by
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
  have h9 := refineBox_sound h8 hf cuts9_checked
  exact refineBox_sound h9 hf cuts10_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlpmStage1.Coordinates
