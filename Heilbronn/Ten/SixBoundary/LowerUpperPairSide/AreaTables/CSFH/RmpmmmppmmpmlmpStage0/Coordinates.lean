module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmpStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.LowerPlacement

/-! The coordinate refinements following CS_FH/rmpmmmppmmpmLmp-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmpStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((1),[2]), ((-1),[0, 2]), ((1),[0, 4]), ((-347/500),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hb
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

def factor2 : Polynomial := [((1),[2, 7]), ((-1),[0, 2]), ((1),[0, 6]), ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12]), ((-172793/500000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(172793/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-93/91),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor5 : Polynomial := [((1),[2, 13]), ((-1),[0, 2]), ((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-93/91),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hc := S.domain.quad_checked hs (q := (0,2,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor6 : Polynomial := [((-1),[5, 8]), ((1),[4, 5]), ((1),[8, 13]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[12]), ((-449/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hc := S.domain.quad_checked hs (q := (4,5,7,9)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor7 : Polynomial := [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12]), ((-347/500),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hb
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

def factor9 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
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

def factor12 : Polynomial := [((1),[1, 9]), ((-1),[0, 1]), ((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-93/125),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor13 : Polynomial := [((1),[2, 5]), ((-135501/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hc := S.lower_support_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hc ⊢
  linarith only [hc]

def factor14 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[5, 6]), ((-1),[0, 6]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1]), ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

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
  [⟨0,0,false,(221471/500000)⟩, ⟨0,2,true,(363063/500000)⟩,
   ⟨1,13,false,(141857/250000)⟩, ⟨2,7,true,(33391/250000)⟩,
   ⟨3,11,true,(465449/1000000)⟩, ⟨4,12,true,(889173/1000000)⟩,
   ⟨5,13,true,(148189/1000000)⟩, ⟨6,9,false,(108687/200000)⟩]

def state0 : Box := [((119863/1000000),(221471/500000)), ((21139/200000),(201211/500000)), ((363063/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(458097/1000000)), ((614811/1000000),(1)), ((21133/200000),(675113/1000000)), ((33391/250000),(774649/1000000)), ((154439/250000),(106281/125000)), ((212863/1000000),(108687/200000)), ((39739/200000),(606731/1000000)), ((465449/1000000),(444261/500000)), ((889173/1000000),(1)), ((148189/1000000),(141857/250000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,0,false,(219703/500000)⟩, ⟨1,2,false,(2742/3125)⟩,
   ⟨8,6,false,(333623/500000)⟩, ⟨8,7,false,(386793/500000)⟩,
   ⟨9,8,false,(848337/1000000)⟩, ⟨10,10,false,(294629/500000)⟩,
   ⟨11,9,true,(230361/1000000)⟩, ⟨2,7,true,(134703/1000000)⟩]

def state1 : Box := [((119863/1000000),(219703/500000)), ((21139/200000),(201211/500000)), ((363063/500000),(2742/3125)), ((606061/1000000),(907/1000)), ((21139/200000),(458097/1000000)), ((614811/1000000),(1)), ((21133/200000),(333623/500000)), ((134703/1000000),(386793/500000)), ((154439/250000),(848337/1000000)), ((230361/1000000),(108687/200000)), ((39739/200000),(294629/500000)), ((465449/1000000),(444261/500000)), ((889173/1000000),(1)), ((148189/1000000),(141857/250000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨3,11,true,(471077/1000000)⟩, ⟨12,8,true,(309157/500000)⟩,
   ⟨5,13,true,(148341/1000000)⟩, ⟨6,9,false,(543409/1000000)⟩,
   ⟨13,5,true,(61771/100000)⟩, ⟨14,0,true,(60253/500000)⟩,
   ⟨15,1,true,(52871/500000)⟩, ⟨0,0,false,(437447/1000000)⟩]

def state2 : Box := [((60253/500000),(437447/1000000)), ((52871/500000),(201211/500000)), ((363063/500000),(2742/3125)), ((606061/1000000),(907/1000)), ((21139/200000),(458097/1000000)), ((61771/100000),(1)), ((21133/200000),(333623/500000)), ((134703/1000000),(386793/500000)), ((309157/500000),(848337/1000000)), ((230361/1000000),(543409/1000000)), ((39739/200000),(294629/500000)), ((471077/1000000),(444261/500000)), ((889173/1000000),(1)), ((148341/1000000),(141857/250000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨0,2,true,(363161/500000)⟩, ⟨16,4,true,(52871/500000)⟩,
   ⟨1,2,false,(109677/125000)⟩, ⟨1,13,false,(113437/200000)⟩,
   ⟨17,6,true,(52871/500000)⟩, ⟨8,6,false,(333113/500000)⟩,
   ⟨8,7,false,(193373/250000)⟩, ⟨9,8,false,(212081/250000)⟩]

def state3 : Box := [((60253/500000),(437447/1000000)), ((52871/500000),(201211/500000)), ((363161/500000),(109677/125000)), ((606061/1000000),(907/1000)), ((52871/500000),(458097/1000000)), ((61771/100000),(1)), ((52871/500000),(333113/500000)), ((134703/1000000),(193373/250000)), ((309157/500000),(212081/250000)), ((230361/1000000),(543409/1000000)), ((39739/200000),(294629/500000)), ((471077/1000000),(444261/500000)), ((889173/1000000),(1)), ((148341/1000000),(113437/200000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨10,10,false,(117377/200000)⟩, ⟨11,9,true,(57679/250000)⟩,
   ⟨18,10,true,(99371/500000)⟩, ⟨2,7,true,(67499/500000)⟩,
   ⟨3,11,true,(471623/1000000)⟩, ⟨12,8,true,(618533/1000000)⟩,
   ⟨4,12,true,(889457/1000000)⟩, ⟨5,13,true,(74493/500000)⟩]

def state4 : Box := [((60253/500000),(437447/1000000)), ((52871/500000),(201211/500000)), ((363161/500000),(109677/125000)), ((606061/1000000),(907/1000)), ((52871/500000),(458097/1000000)), ((61771/100000),(1)), ((52871/500000),(333113/500000)), ((67499/500000),(193373/250000)), ((618533/1000000),(212081/250000)), ((57679/250000),(543409/1000000)), ((99371/500000),(117377/200000)), ((471623/1000000),(444261/500000)), ((889457/1000000),(1)), ((74493/500000),(113437/200000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨6,9,false,(271447/500000)⟩, ⟨13,5,true,(617727/1000000)⟩,
   ⟨19,3,true,(606093/1000000)⟩]

def state5 : Box := [((60253/500000),(437447/1000000)), ((52871/500000),(201211/500000)), ((363161/500000),(109677/125000)), ((606093/1000000),(907/1000)), ((52871/500000),(458097/1000000)), ((617727/1000000),(1)), ((52871/500000),(333113/500000)), ((67499/500000),(193373/250000)), ((618533/1000000),(212081/250000)), ((57679/250000),(271447/500000)), ((99371/500000),(117377/200000)), ((471623/1000000),(444261/500000)), ((889457/1000000),(1)), ((74493/500000),(113437/200000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmpStage0.Coordinates
