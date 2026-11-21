module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.OccupiedRight

/-! The coordinate refinements following CS_FH/rmpmmmppmmpmHm-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12]), ((-347/500),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[5, 12]), ((-1),[0, 12]), ((-449513/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,9),true,(449513/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2]), ((667879/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(667879/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7]), ((-179559/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,6,9),true,(179559/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12]), ((-182889/500000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,8,9),true,(182889/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-449/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hc := S.domain.quad_checked hs (q := (0,1,8,4)) (ps := [6]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor12 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-93/91),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor13 : Polynomial := [((551/1000),[]), ((-1),[3, 4]), ((1),[0, 4]), ((-1),[7]), ((1),[3, 6]), ((-1),[0, 6])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hc := S.domain.quad_checked hs (q := (0,6,3,4)) (ps := [8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor14 : Polynomial := [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-93/125),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hc := S.domain.quad_checked hs (q := (2,9,4,6)) (ps := [7, 8]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor15 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-449/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hc := S.domain.quad_checked hs (q := (2,9,4,8)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor16 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1]), ((-347/500),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5]), ((-347/500),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[1, 13]), ((-1),[0, 1]), ((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-93/125),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factor20 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-135501/250000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hd := Bracket.read_sound hs (b := (1,3,7)) (sg := false) (by decide +kernel)
  have hc := S.occupied_right_cost 1 hd
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [hc]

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
  [⟨0,13,false,(482631/1000000)⟩, ⟨1,0,false,(550487/1000000)⟩,
   ⟨2,4,false,(44799/62500)⟩, ⟨3,8,false,(858011/1000000)⟩,
   ⟨4,8,true,(116851/200000)⟩, ⟨5,11,false,(108583/125000)⟩,
   ⟨6,9,true,(109351/500000)⟩, ⟨7,9,false,(24189/40000)⟩]

def state0 : Box := [((78343/500000),(550487/1000000)), ((55137/500000),(285151/1000000)), ((135501/250000),(881577/1000000)), ((30459/50000),(907/1000)), ((458097/1000000),(44799/62500)), ((11253/15625),(1)), ((1427/10000),(49387/125000)), ((154211/1000000),(547889/1000000)), ((116851/200000),(858011/1000000)), ((109351/500000),(24189/40000)), ((412219/1000000),(683333/1000000)), ((247569/500000),(108583/125000)), ((211553/250000),(1)), ((4823/40000),(482631/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨8,7,true,(2422/15625)⟩, ⟨9,11,true,(124447/250000)⟩,
   ⟨10,6,true,(17857/125000)⟩, ⟨11,10,true,(417037/1000000)⟩,
   ⟨12,0,true,(156811/1000000)⟩, ⟨13,7,false,(547303/1000000)⟩,
   ⟨14,6,false,(197371/500000)⟩, ⟨15,10,false,(681751/1000000)⟩]

def state1 : Box := [((156811/1000000),(550487/1000000)), ((55137/500000),(285151/1000000)), ((135501/250000),(881577/1000000)), ((30459/50000),(907/1000)), ((458097/1000000),(44799/62500)), ((11253/15625),(1)), ((17857/125000),(197371/500000)), ((2422/15625),(547303/1000000)), ((116851/200000),(858011/1000000)), ((109351/500000),(24189/40000)), ((417037/1000000),(681751/1000000)), ((124447/250000),(108583/125000)), ((211553/250000),(1)), ((4823/40000),(482631/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨16,1,true,(22059/200000)⟩, ⟨0,13,false,(482483/1000000)⟩,
   ⟨17,12,true,(846231/1000000)⟩, ⟨18,5,true,(720221/1000000)⟩,
   ⟨3,8,false,(428999/500000)⟩, ⟨5,11,false,(108527/125000)⟩,
   ⟨6,9,true,(1367/6250)⟩, ⟨7,9,false,(604639/1000000)⟩]

def state2 : Box := [((156811/1000000),(550487/1000000)), ((22059/200000),(285151/1000000)), ((135501/250000),(881577/1000000)), ((30459/50000),(907/1000)), ((458097/1000000),(44799/62500)), ((720221/1000000),(1)), ((17857/125000),(197371/500000)), ((2422/15625),(547303/1000000)), ((116851/200000),(428999/500000)), ((1367/6250),(604639/1000000)), ((417037/1000000),(681751/1000000)), ((124447/250000),(108527/125000)), ((846231/1000000),(1)), ((4823/40000),(482483/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨8,7,true,(155143/1000000)⟩, ⟨9,11,true,(99577/200000)⟩,
   ⟨10,6,true,(14293/100000)⟩, ⟨11,10,true,(417097/1000000)⟩,
   ⟨19,11,true,(124581/250000)⟩, ⟨13,7,false,(273641/500000)⟩,
   ⟨14,6,false,(197311/500000)⟩, ⟨15,10,false,(681673/1000000)⟩]

def state3 : Box := [((156811/1000000),(550487/1000000)), ((22059/200000),(285151/1000000)), ((135501/250000),(881577/1000000)), ((30459/50000),(907/1000)), ((458097/1000000),(44799/62500)), ((720221/1000000),(1)), ((14293/100000),(197311/500000)), ((155143/1000000),(273641/500000)), ((116851/200000),(428999/500000)), ((1367/6250),(604639/1000000)), ((417097/1000000),(681673/1000000)), ((124581/250000),(108527/125000)), ((846231/1000000),(1)), ((4823/40000),(482483/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨20,3,true,(121839/200000)⟩, ⟨3,8,false,(857987/1000000)⟩,
   ⟨4,8,true,(58427/100000)⟩, ⟨8,7,true,(155193/1000000)⟩,
   ⟨11,10,true,(417363/1000000)⟩, ⟨19,11,true,(498357/1000000)⟩,
   ⟨14,6,false,(394601/1000000)⟩]

def state4 : Box := [((156811/1000000),(550487/1000000)), ((22059/200000),(285151/1000000)), ((135501/250000),(881577/1000000)), ((121839/200000),(907/1000)), ((458097/1000000),(44799/62500)), ((720221/1000000),(1)), ((14293/100000),(394601/1000000)), ((155193/1000000),(273641/500000)), ((58427/100000),(857987/1000000)), ((1367/6250),(604639/1000000)), ((417363/1000000),(681673/1000000)), ((498357/1000000),(108527/125000)), ((846231/1000000),(1)), ((4823/40000),(482483/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state4.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  exact refineBox_sound h3 hf cuts4_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhmStage1.Coordinates
