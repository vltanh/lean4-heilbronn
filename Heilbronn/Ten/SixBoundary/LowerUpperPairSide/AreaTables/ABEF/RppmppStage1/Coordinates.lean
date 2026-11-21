module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following AB_EF/rppmpp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppStage1.Coordinates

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

def factor1 : Polynomial := [((153/500),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[5]), ((-1),[0]), ((-704887/1000000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,5),true,(704887/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hb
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

def factor5 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-306799/1000000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(306799/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2]), ((137253/250000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),false,(137253/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[5, 8]), ((-1),[0, 8]), ((-104829/500000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,5,7),true,(104829/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10]), ((-161091/500000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,8),true,(161091/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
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

def factor11 : Polynomial := [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8]), ((-62491/200000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,7),true,(62491/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5]), ((277879/500000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,5,8),false,(277879/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-284141/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(284141/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-449/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hc := S.domain.quad_checked hs (q := (2,8,4,5)) (ps := [7]) (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  linarith only [hc]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]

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
   factor16_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(120279/1000000)⟩, ⟨0,1,false,(276231/500000)⟩,
   ⟨0,2,true,(87591/200000)⟩, ⟨1,0,false,(35281/125000)⟩,
   ⟨2,5,true,(412583/500000)⟩, ⟨3,13,true,(120279/1000000)⟩,
   ⟨4,2,false,(220447/250000)⟩, ⟨4,12,true,(38439/62500)⟩]

def state0 : Box := [((120279/1000000),(35281/125000)), ((108609/1000000),(276231/500000)), ((87591/200000),(220447/250000)), ((16693/40000),(907/1000)), ((175841/1000000),(587523/1000000)), ((412583/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9313/40000),(352873/500000)), ((70563/250000),(86959/125000)), ((37481/100000),(113043/125000)), ((253693/500000),(436543/500000)), ((38439/62500),(1)), ((120279/1000000),(741837/1000000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨4,13,false,(741533/1000000)⟩, ⟨5,4,true,(184971/1000000)⟩,
   ⟨6,4,false,(572543/1000000)⟩, ⟨7,8,true,(238323/1000000)⟩,
   ⟨8,1,true,(28321/250000)⟩, ⟨9,9,true,(284071/1000000)⟩,
   ⟨10,8,false,(700941/1000000)⟩, ⟨11,9,false,(665381/1000000)⟩]

def state1 : Box := [((120279/1000000),(35281/125000)), ((28321/250000),(276231/500000)), ((87591/200000),(220447/250000)), ((16693/40000),(907/1000)), ((184971/1000000),(572543/1000000)), ((412583/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((238323/1000000),(700941/1000000)), ((284071/1000000),(665381/1000000)), ((37481/100000),(113043/125000)), ((253693/500000),(436543/500000)), ((38439/62500),(1)), ((120279/1000000),(741533/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨12,11,false,(872143/1000000)⟩, ⟨13,10,false,(88627/100000)⟩,
   ⟨14,11,true,(103151/200000)⟩, ⟨15,3,true,(16781/40000)⟩,
   ⟨16,10,true,(191913/500000)⟩, ⟨0,0,true,(60507/500000)⟩,
   ⟨0,1,false,(552291/1000000)⟩, ⟨0,2,true,(442781/1000000)⟩]

def state2 : Box := [((60507/500000),(35281/125000)), ((28321/250000),(552291/1000000)), ((442781/1000000),(220447/250000)), ((16781/40000),(907/1000)), ((184971/1000000),(572543/1000000)), ((412583/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((238323/1000000),(700941/1000000)), ((284071/1000000),(665381/1000000)), ((191913/500000),(88627/100000)), ((103151/200000),(872143/1000000)), ((38439/62500),(1)), ((120279/1000000),(741533/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨1,0,false,(70059/250000)⟩, ⟨2,5,true,(825901/1000000)⟩,
   ⟨3,13,true,(60507/500000)⟩, ⟨4,2,false,(440839/500000)⟩,
   ⟨4,12,true,(309831/500000)⟩, ⟨4,13,false,(7401/10000)⟩,
   ⟨5,4,true,(37123/200000)⟩, ⟨6,4,false,(285703/500000)⟩]

def state3 : Box := [((60507/500000),(70059/250000)), ((28321/250000),(552291/1000000)), ((442781/1000000),(440839/500000)), ((16781/40000),(907/1000)), ((37123/200000),(285703/500000)), ((825901/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((238323/1000000),(700941/1000000)), ((284071/1000000),(665381/1000000)), ((191913/500000),(88627/100000)), ((103151/200000),(872143/1000000)), ((309831/500000),(1)), ((60507/500000),(7401/10000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨7,8,true,(119261/500000)⟩, ⟨8,1,true,(12471/100000)⟩,
   ⟨9,9,true,(57043/200000)⟩, ⟨10,8,false,(87523/125000)⟩,
   ⟨11,9,false,(665363/1000000)⟩, ⟨12,11,false,(174261/200000)⟩,
   ⟨13,10,false,(88031/100000)⟩, ⟨14,11,true,(519731/1000000)⟩]

def state4 : Box := [((60507/500000),(70059/250000)), ((12471/100000),(552291/1000000)), ((442781/1000000),(440839/500000)), ((16781/40000),(907/1000)), ((37123/200000),(285703/500000)), ((825901/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((119261/500000),(87523/125000)), ((57043/200000),(665363/1000000)), ((191913/500000),(88031/100000)), ((519731/1000000),(174261/200000)), ((309831/500000),(1)), ((60507/500000),(7401/10000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨15,3,true,(425001/1000000)⟩, ⟨16,10,true,(15489/40000)⟩,
   ⟨0,0,true,(61429/500000)⟩, ⟨0,1,false,(109963/200000)⟩,
   ⟨0,2,true,(456573/1000000)⟩, ⟨1,0,false,(139439/500000)⟩,
   ⟨2,5,true,(165549/200000)⟩, ⟨3,13,true,(61429/500000)⟩]

def state5 : Box := [((61429/500000),(139439/500000)), ((12471/100000),(109963/200000)), ((456573/1000000),(440839/500000)), ((425001/1000000),(907/1000)), ((37123/200000),(285703/500000)), ((165549/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((119261/500000),(87523/125000)), ((57043/200000),(665363/1000000)), ((15489/40000),(88031/100000)), ((519731/1000000),(174261/200000)), ((309831/500000),(1)), ((61429/500000),(7401/10000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨4,2,false,(4407/5000)⟩, ⟨4,12,true,(316359/500000)⟩,
   ⟨4,13,false,(91983/125000)⟩, ⟨5,4,true,(187223/1000000)⟩,
   ⟨6,4,false,(568249/1000000)⟩, ⟨7,8,true,(14939/62500)⟩,
   ⟨8,1,true,(64719/500000)⟩, ⟨9,9,true,(288077/1000000)⟩]

def state6 : Box := [((61429/500000),(139439/500000)), ((64719/500000),(109963/200000)), ((456573/1000000),(4407/5000)), ((425001/1000000),(907/1000)), ((187223/1000000),(568249/1000000)), ((165549/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((14939/62500),(87523/125000)), ((288077/1000000),(665363/1000000)), ((15489/40000),(88031/100000)), ((519731/1000000),(174261/200000)), ((316359/500000),(1)), ((61429/500000),(91983/125000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨10,8,false,(698189/1000000)⟩, ⟨11,9,false,(166329/250000)⟩,
   ⟨12,11,false,(870989/1000000)⟩, ⟨13,10,false,(175201/200000)⟩,
   ⟨14,11,true,(130999/250000)⟩, ⟨15,3,true,(42731/100000)⟩,
   ⟨16,10,true,(395841/1000000)⟩]

def state7 : Box := [((61429/500000),(139439/500000)), ((64719/500000),(109963/200000)), ((456573/1000000),(4407/5000)), ((42731/100000),(907/1000)), ((187223/1000000),(568249/1000000)), ((165549/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((14939/62500),(698189/1000000)), ((288077/1000000),(166329/250000)), ((395841/1000000),(175201/200000)), ((130999/250000),(870989/1000000)), ((316359/500000),(1)), ((61429/500000),(91983/125000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state7.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  have h6 := refineBox_sound h5 hf cuts6_checked
  exact refineBox_sound h6 hf cuts7_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppStage1.Coordinates
