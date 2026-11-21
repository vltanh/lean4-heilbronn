module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_FH/rmpppppmmpmHpp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[1, 3]), ((-1),[0, 1]), ((1),[0]), ((-347/500),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,3),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12]), ((-165803/500000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,9),true,(165803/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-362343/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(362343/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2]), ((-1),[1]), ((-312861/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),true,(312861/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((86719/125000),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,4),true,(38281/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor7 : Polynomial := [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12]), ((-94769/250000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,9),true,(94769/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-104869/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(104869/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5]), ((-194851/1000000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),true,(194851/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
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

def factor12 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((1),[2, 7]), ((-1),[0, 2]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3]), ((-231287/500000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,8),true,(231287/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-163673/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(163673/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[6, 9]), ((-1),[0, 6]), ((-1),[7, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor18 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-449/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hc := S.domain.quad_checked hs (q := (0,2,9,7)) (ps := [6]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor19 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-93/125),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hc := S.domain.quad_checked hs (q := (0,2,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor20 : Polynomial := [((551/1000),[]), ((-1),[3, 4]), ((1),[1, 3]), ((1),[4, 7]), ((-1),[1, 7]), ((-1),[6])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hc := S.domain.quad_checked hs (q := (1,3,4,6)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]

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
   factor20_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(6544/15625)⟩, ⟨0,3,true,(147603/200000)⟩,
   ⟨1,13,true,(161883/1000000)⟩, ⟨2,5,true,(781159/1000000)⟩,
   ⟨3,1,false,(562593/1000000)⟩, ⟨4,4,false,(432611/500000)⟩,
   ⟨5,2,false,(218797/250000)⟩, ⟨5,12,true,(809153/1000000)⟩]

def state0 : Box := [((6544/15625),(318567/500000)), ((210719/1000000),(562593/1000000)), ((321439/500000),(218797/250000)), ((147603/200000),(907/1000)), ((321439/500000),(432611/500000)), ((781159/1000000),(1)), ((35933/200000),(33339/62500)), ((107689/500000),(516033/1000000)), ((469427/1000000),(389331/500000)), ((384251/1000000),(629913/1000000)), ((166537/1000000),(108199/200000)), ((652899/1000000),(891513/1000000)), ((809153/1000000),(1)), ((161883/1000000),(547143/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨6,4,true,(16081/25000)⟩, ⟨7,13,false,(545673/1000000)⟩,
   ⟨8,6,true,(4511/25000)⟩, ⟨9,10,true,(169961/1000000)⟩,
   ⟨10,8,false,(778359/1000000)⟩, ⟨11,11,false,(445597/500000)⟩,
   ⟨12,8,true,(93983/200000)⟩, ⟨13,7,true,(6749/31250)⟩]

def state1 : Box := [((6544/15625),(318567/500000)), ((210719/1000000),(562593/1000000)), ((321439/500000),(218797/250000)), ((147603/200000),(907/1000)), ((16081/25000),(432611/500000)), ((781159/1000000),(1)), ((4511/25000),(33339/62500)), ((6749/31250),(516033/1000000)), ((93983/200000),(778359/1000000)), ((384251/1000000),(629913/1000000)), ((169961/1000000),(108199/200000)), ((652899/1000000),(445597/500000)), ((809153/1000000),(1)), ((161883/1000000),(545673/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨14,10,false,(537039/1000000)⟩, ⟨15,9,false,(78619/125000)⟩,
   ⟨16,7,false,(128939/250000)⟩, ⟨17,2,true,(16081/25000)⟩,
   ⟨18,9,true,(24049/62500)⟩, ⟨19,11,true,(654537/1000000)⟩,
   ⟨20,6,false,(133269/250000)⟩, ⟨0,0,true,(420039/1000000)⟩]

def state2 : Box := [((420039/1000000),(318567/500000)), ((210719/1000000),(562593/1000000)), ((16081/25000),(218797/250000)), ((147603/200000),(907/1000)), ((16081/25000),(432611/500000)), ((781159/1000000),(1)), ((4511/25000),(133269/250000)), ((6749/31250),(128939/250000)), ((93983/200000),(778359/1000000)), ((24049/62500),(78619/125000)), ((169961/1000000),(537039/1000000)), ((654537/1000000),(445597/500000)), ((809153/1000000),(1)), ((161883/1000000),(545673/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨0,3,true,(184553/250000)⟩, ⟨1,13,true,(162151/1000000)⟩,
   ⟨2,5,true,(391191/500000)⟩, ⟨3,1,false,(562327/1000000)⟩,
   ⟨4,4,false,(108131/125000)⟩, ⟨5,2,false,(875143/1000000)⟩,
   ⟨5,12,true,(202389/250000)⟩, ⟨6,4,true,(128723/200000)⟩]

def state3 : Box := [((420039/1000000),(318567/500000)), ((210719/1000000),(562327/1000000)), ((16081/25000),(875143/1000000)), ((184553/250000),(907/1000)), ((128723/200000),(108131/125000)), ((391191/500000),(1)), ((4511/25000),(133269/250000)), ((6749/31250),(128939/250000)), ((93983/200000),(778359/1000000)), ((24049/62500),(78619/125000)), ((169961/1000000),(537039/1000000)), ((654537/1000000),(445597/500000)), ((202389/250000),(1)), ((162151/1000000),(545673/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨7,13,false,(136409/250000)⟩, ⟨8,6,true,(9041/50000)⟩,
   ⟨9,10,true,(170841/1000000)⟩, ⟨10,8,false,(778259/1000000)⟩,
   ⟨11,11,false,(111389/125000)⟩, ⟨12,8,true,(47029/100000)⟩,
   ⟨13,7,true,(108259/500000)⟩, ⟨14,10,false,(16777/31250)⟩]

def state4 : Box := [((420039/1000000),(318567/500000)), ((210719/1000000),(562327/1000000)), ((16081/25000),(875143/1000000)), ((184553/250000),(907/1000)), ((128723/200000),(108131/125000)), ((391191/500000),(1)), ((9041/50000),(133269/250000)), ((108259/500000),(128939/250000)), ((47029/100000),(778259/1000000)), ((24049/62500),(78619/125000)), ((170841/1000000),(16777/31250)), ((654537/1000000),(111389/125000)), ((202389/250000),(1)), ((162151/1000000),(136409/250000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨15,9,false,(314459/500000)⟩, ⟨16,7,false,(32233/62500)⟩,
   ⟨17,2,true,(128723/200000)⟩, ⟨18,9,true,(192523/500000)⟩,
   ⟨19,11,true,(655541/1000000)⟩, ⟨20,6,false,(106583/200000)⟩,
   ⟨0,0,true,(84067/200000)⟩, ⟨0,3,true,(36913/50000)⟩]

def state5 : Box := [((84067/200000),(318567/500000)), ((210719/1000000),(562327/1000000)), ((128723/200000),(875143/1000000)), ((36913/50000),(907/1000)), ((128723/200000),(108131/125000)), ((391191/500000),(1)), ((9041/50000),(106583/200000)), ((108259/500000),(32233/62500)), ((47029/100000),(778259/1000000)), ((192523/500000),(314459/500000)), ((170841/1000000),(16777/31250)), ((655541/1000000),(111389/125000)), ((202389/250000),(1)), ((162151/1000000),(136409/250000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨1,13,true,(162427/1000000)⟩, ⟨2,5,true,(391339/500000)⟩,
   ⟨3,1,false,(281141/500000)⟩, ⟨4,4,false,(173001/200000)⟩,
   ⟨5,2,false,(875097/1000000)⟩, ⟨5,12,true,(202493/250000)⟩,
   ⟨6,4,true,(128743/200000)⟩, ⟨7,13,false,(545597/1000000)⟩]

def state6 : Box := [((84067/200000),(318567/500000)), ((210719/1000000),(281141/500000)), ((128723/200000),(875097/1000000)), ((36913/50000),(907/1000)), ((128743/200000),(173001/200000)), ((391339/500000),(1)), ((9041/50000),(106583/200000)), ((108259/500000),(32233/62500)), ((47029/100000),(778259/1000000)), ((192523/500000),(314459/500000)), ((170841/1000000),(16777/31250)), ((655541/1000000),(111389/125000)), ((202493/250000),(1)), ((162427/1000000),(545597/1000000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨8,6,true,(180913/1000000)⟩, ⟨9,10,true,(85527/500000)⟩,
   ⟨10,8,false,(194553/250000)⟩, ⟨11,11,false,(222773/250000)⟩,
   ⟨12,8,true,(235221/500000)⟩, ⟨13,7,true,(27099/125000)⟩,
   ⟨14,10,false,(536821/1000000)⟩, ⟨15,9,false,(628903/1000000)⟩]

def state7 : Box := [((84067/200000),(318567/500000)), ((210719/1000000),(281141/500000)), ((128723/200000),(875097/1000000)), ((36913/50000),(907/1000)), ((128743/200000),(173001/200000)), ((391339/500000),(1)), ((180913/1000000),(106583/200000)), ((27099/125000),(32233/62500)), ((235221/500000),(194553/250000)), ((192523/500000),(628903/1000000)), ((85527/500000),(536821/1000000)), ((655541/1000000),(222773/250000)), ((202493/250000),(1)), ((162427/1000000),(545597/1000000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨16,7,false,(128929/250000)⟩, ⟨17,2,true,(128743/200000)⟩,
   ⟨18,9,true,(385153/1000000)⟩, ⟨19,11,true,(65581/100000)⟩,
   ⟨20,6,false,(266439/500000)⟩]

def state8 : Box := [((84067/200000),(318567/500000)), ((210719/1000000),(281141/500000)), ((128743/200000),(875097/1000000)), ((36913/50000),(907/1000)), ((128743/200000),(173001/200000)), ((391339/500000),(1)), ((180913/1000000),(266439/500000)), ((27099/125000),(128929/250000)), ((235221/500000),(194553/250000)), ((385153/1000000),(628903/1000000)), ((85527/500000),(536821/1000000)), ((65581/100000),(222773/250000)), ((202493/250000),(1)), ((162427/1000000),(545597/1000000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhppStage1.Coordinates
