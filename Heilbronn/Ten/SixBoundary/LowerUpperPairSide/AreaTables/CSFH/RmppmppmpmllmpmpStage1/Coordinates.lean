module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmpStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight

/-! The coordinate refinements following CS_FH/rmppmppmpmLLmpmp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmpStage1.Coordinates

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

def factor2 : Polynomial := [((119387/200000),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(80613/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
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

def factor5 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-347/500),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12]), ((-522297/1000000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(522297/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-6219/31250),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(6219/31250)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-87383/200000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(87383/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[5, 10]), ((-1),[0, 10]), ((-22437/125000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,8),true,(22437/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hb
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

def factor12 : Polynomial := [((1),[4, 9]), ((-1),[2, 9]), ((-1),[8]), ((1),[2]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-421063/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(421063/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12]), ((-347/500),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6]), ((-359779/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,6),true,(359779/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor20 : Polynomial := [((-1),[6, 11]), ((1),[7, 10]), ((-1),[2, 7]), ((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-449/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hc := S.domain.quad_checked hs (q := (2,9,8,6)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor21 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

def factor22 : Polynomial := [((1),[8, 11]), ((-1),[2, 11]), ((-1),[9, 10]), ((1),[2, 9]), ((-93/1000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor22.eval phys := by
  unfold factor22
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hb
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
  [⟨0,0,true,(60603/500000)⟩, ⟨1,1,true,(52913/500000)⟩,
   ⟨2,3,false,(822849/1000000)⟩, ⟨3,13,true,(15151/125000)⟩,
   ⟨4,2,false,(433727/500000)⟩, ⟨5,4,true,(339347/500000)⟩,
   ⟨6,3,true,(76241/125000)⟩, ⟨6,13,false,(315801/1000000)⟩]

def state0 : Box := [((60603/500000),(55023/250000)), ((52913/500000),(182657/500000)), ((339011/500000),(433727/500000)), ((76241/125000),(822849/1000000)), ((339347/500000),(873099/1000000)), ((918917/1000000),(1)), ((96317/500000),(1027/2000)), ((307519/1000000),(158057/250000)), ((456693/1000000),(780399/1000000)), ((53527/250000),(268449/500000)), ((181697/1000000),(679461/2000000)), ((815103/1000000),(880467/1000000)), ((913923/1000000),(1)), ((15151/125000),(315801/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,6,true,(45291/200000)⟩, ⟨8,6,false,(31731/62500)⟩,
   ⟨8,7,false,(631733/1000000)⟩, ⟨9,8,true,(19887/40000)⟩,
   ⟨10,10,true,(51063/250000)⟩, ⟨11,9,false,(516759/1000000)⟩,
   ⟨12,8,false,(194343/250000)⟩, ⟨13,5,true,(185997/200000)⟩]

def state1 : Box := [((60603/500000),(55023/250000)), ((52913/500000),(182657/500000)), ((339011/500000),(433727/500000)), ((76241/125000),(822849/1000000)), ((339347/500000),(873099/1000000)), ((185997/200000),(1)), ((45291/200000),(31731/62500)), ((307519/1000000),(631733/1000000)), ((19887/40000),(194343/250000)), ((53527/250000),(516759/1000000)), ((51063/250000),(679461/2000000)), ((815103/1000000),(880467/1000000)), ((913923/1000000),(1)), ((15151/125000),(315801/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,11,false,(870817/1000000)⟩, ⟨14,9,true,(107103/500000)⟩,
   ⟨15,7,true,(324879/1000000)⟩, ⟨16,9,false,(245431/500000)⟩,
   ⟨17,0,false,(20543/100000)⟩, ⟨17,11,true,(407603/500000)⟩,
   ⟨17,12,true,(462907/500000)⟩, ⟨18,7,false,(120021/200000)⟩]

def state2 : Box := [((60603/500000),(20543/100000)), ((52913/500000),(182657/500000)), ((339011/500000),(433727/500000)), ((76241/125000),(822849/1000000)), ((339347/500000),(873099/1000000)), ((185997/200000),(1)), ((45291/200000),(31731/62500)), ((324879/1000000),(120021/200000)), ((19887/40000),(194343/250000)), ((107103/500000),(245431/500000)), ((51063/250000),(679461/2000000)), ((407603/500000),(870817/1000000)), ((462907/500000),(1)), ((15151/125000),(315801/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨19,2,true,(339347/500000)⟩, ⟨19,4,false,(433727/500000)⟩,
   ⟨20,6,false,(480859/1000000)⟩, ⟨21,1,false,(341309/1000000)⟩,
   ⟨0,0,true,(61053/500000)⟩, ⟨1,1,true,(21187/200000)⟩,
   ⟨2,3,false,(25679/31250)⟩, ⟨3,13,true,(30531/250000)⟩]

def state3 : Box := [((61053/500000),(20543/100000)), ((21187/200000),(341309/1000000)), ((339347/500000),(433727/500000)), ((76241/125000),(25679/31250)), ((339347/500000),(433727/500000)), ((185997/200000),(1)), ((45291/200000),(480859/1000000)), ((324879/1000000),(120021/200000)), ((19887/40000),(194343/250000)), ((107103/500000),(245431/500000)), ((51063/250000),(679461/2000000)), ((407603/500000),(870817/1000000)), ((462907/500000),(1)), ((30531/250000),(315801/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨4,2,false,(216767/250000)⟩, ⟨5,4,true,(68097/100000)⟩,
   ⟨6,3,true,(76991/125000)⟩, ⟨6,13,false,(312657/1000000)⟩,
   ⟨7,6,true,(226687/1000000)⟩, ⟨9,8,true,(99537/200000)⟩,
   ⟨10,10,true,(102231/500000)⟩, ⟨22,8,true,(20289/40000)⟩]

def state4 : Box := [((61053/500000),(20543/100000)), ((21187/200000),(341309/1000000)), ((339347/500000),(216767/250000)), ((76991/125000),(25679/31250)), ((68097/100000),(433727/500000)), ((185997/200000),(1)), ((226687/1000000),(480859/1000000)), ((324879/1000000),(120021/200000)), ((20289/40000),(194343/250000)), ((107103/500000),(245431/500000)), ((102231/500000),(679461/2000000)), ((407603/500000),(870817/1000000)), ((462907/500000),(1)), ((30531/250000),(312657/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨12,8,false,(387129/500000)⟩, ⟨13,5,true,(930431/1000000)⟩,
   ⟨13,11,false,(870551/1000000)⟩, ⟨14,9,true,(43023/200000)⟩,
   ⟨15,7,true,(327049/1000000)⟩, ⟨16,9,false,(488513/1000000)⟩,
   ⟨17,0,false,(51139/250000)⟩, ⟨17,11,true,(816109/1000000)⟩]

def state5 : Box := [((61053/500000),(51139/250000)), ((21187/200000),(341309/1000000)), ((339347/500000),(216767/250000)), ((76991/125000),(25679/31250)), ((68097/100000),(433727/500000)), ((930431/1000000),(1)), ((226687/1000000),(480859/1000000)), ((327049/1000000),(120021/200000)), ((20289/40000),(387129/500000)), ((43023/200000),(488513/1000000)), ((102231/500000),(679461/2000000)), ((816109/1000000),(870551/1000000)), ((462907/500000),(1)), ((30531/250000),(312657/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨17,12,true,(46363/50000)⟩, ⟨18,7,false,(59981/100000)⟩,
   ⟨19,2,true,(68097/100000)⟩, ⟨19,4,false,(216767/250000)⟩,
   ⟨20,6,false,(239297/500000)⟩, ⟨21,1,false,(34041/100000)⟩,
   ⟨0,0,true,(61093/500000)⟩, ⟨2,3,false,(102419/125000)⟩]

def state6 : Box := [((61093/500000),(51139/250000)), ((21187/200000),(34041/100000)), ((68097/100000),(216767/250000)), ((76991/125000),(102419/125000)), ((68097/100000),(216767/250000)), ((930431/1000000),(1)), ((226687/1000000),(239297/500000)), ((327049/1000000),(59981/100000)), ((20289/40000),(387129/500000)), ((43023/200000),(488513/1000000)), ((102231/500000),(679461/2000000)), ((816109/1000000),(870551/1000000)), ((46363/50000),(1)), ((30531/250000),(312657/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨3,13,true,(61093/500000)⟩, ⟨4,2,false,(866603/1000000)⟩,
   ⟨5,4,true,(340547/500000)⟩, ⟨6,3,true,(308297/500000)⟩,
   ⟨6,13,false,(77549/250000)⟩, ⟨7,6,true,(56677/250000)⟩,
   ⟨10,10,true,(639/3125)⟩, ⟨22,8,true,(63713/125000)⟩]

def state7 : Box := [((61093/500000),(51139/250000)), ((21187/200000),(34041/100000)), ((68097/100000),(866603/1000000)), ((308297/500000),(102419/125000)), ((340547/500000),(216767/250000)), ((930431/1000000),(1)), ((56677/250000),(239297/500000)), ((327049/1000000),(59981/100000)), ((63713/125000),(387129/500000)), ((43023/200000),(488513/1000000)), ((639/3125),(679461/2000000)), ((816109/1000000),(870551/1000000)), ((46363/50000),(1)), ((61093/500000),(77549/250000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨12,8,false,(773831/1000000)⟩, ⟨13,5,true,(46609/50000)⟩,
   ⟨13,11,false,(435031/500000)⟩, ⟨14,9,true,(107593/500000)⟩,
   ⟨15,7,true,(40909/125000)⟩, ⟨16,9,false,(24343/50000)⟩,
   ⟨17,0,false,(203783/1000000)⟩, ⟨17,11,true,(408093/500000)⟩]

def state8 : Box := [((61093/500000),(203783/1000000)), ((21187/200000),(34041/100000)), ((68097/100000),(866603/1000000)), ((308297/500000),(102419/125000)), ((340547/500000),(216767/250000)), ((46609/50000),(1)), ((56677/250000),(239297/500000)), ((40909/125000),(59981/100000)), ((63713/125000),(773831/1000000)), ((107593/500000),(24343/50000)), ((639/3125),(679461/2000000)), ((408093/500000),(435031/500000)), ((46363/50000),(1)), ((61093/500000),(77549/250000))]

theorem cuts8_checked : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut :=
  [⟨17,12,true,(927961/1000000)⟩, ⟨18,7,false,(599267/1000000)⟩,
   ⟨19,2,true,(340547/500000)⟩, ⟨19,4,false,(866603/1000000)⟩,
   ⟨20,6,false,(238623/500000)⟩, ⟨21,1,false,(338497/1000000)⟩]

def state9 : Box := [((61093/500000),(203783/1000000)), ((21187/200000),(338497/1000000)), ((340547/500000),(866603/1000000)), ((308297/500000),(102419/125000)), ((340547/500000),(866603/1000000)), ((46609/50000),(1)), ((56677/250000),(238623/500000)), ((40909/125000),(599267/1000000)), ((63713/125000),(773831/1000000)), ((107593/500000),(24343/50000)), ((639/3125),(679461/2000000)), ((408093/500000),(435031/500000)), ((927961/1000000),(1)), ((61093/500000),(77549/250000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmpStage1.Coordinates
