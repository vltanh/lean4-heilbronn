module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts

/-! The coordinate refinements following CS_EF/rmpmppppp-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage1.Coordinates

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

def factor2 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-142541/500000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(142541/500000)⟩ : Endpoint) (by decide +kernel)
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

def factor5 : Polynomial := [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2]), ((-347/500),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,9),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5]), ((-357607/500000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,5,9),true,(357607/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((907/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((1),[2, 9]), ((-1),[1, 9]), ((-12387/125000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,7),true,(12387/125000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((168269/200000),[]), ((1),[3, 10])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,8),true,(31731/200000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3]), ((-166297/500000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,8),true,(166297/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor12 : Polynomial := [((1),[8, 11]), ((-1),[2, 11]), ((-1),[9, 10]), ((1),[2, 9]), ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor13 : Polynomial := [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2]), ((-15419/100000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,7),true,(15419/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2]), ((-38999/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(38999/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((1),[8, 13]), ((-1),[1, 13]), ((-1),[9, 12]), ((1),[1, 9]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at hb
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

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]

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
   factor18_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(69057/500000)⟩, ⟨1,0,false,(116811/200000)⟩,
   ⟨1,1,true,(55137/500000)⟩, ⟨2,4,true,(55137/500000)⟩,
   ⟨3,2,true,(504477/1000000)⟩, ⟨4,2,false,(777749/1000000)⟩,
   ⟨4,3,true,(169059/250000)⟩, ⟨4,13,false,(17983/25000)⟩]

def state0 : Box := [((69057/500000),(116811/200000)), ((55137/500000),(7313/31250)), ((504477/1000000),(777749/1000000)), ((169059/250000),(907/1000)), ((55137/500000),(7313/31250)), ((663267/1000000),(981463/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8797/20000),(777749/1000000)), ((69057/500000),(487831/1000000)), ((322379/1000000),(627773/1000000)), ((199473/500000),(803657/1000000)), ((227421/250000),(1)), ((122139/250000),(17983/25000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,4,false,(114277/500000)⟩, ⟨5,12,true,(457459/500000)⟩,
   ⟨5,13,true,(503489/1000000)⟩, ⟨6,5,true,(140169/200000)⟩,
   ⟨7,5,false,(121921/125000)⟩, ⟨8,9,true,(148463/1000000)⟩,
   ⟨9,8,false,(192381/250000)⟩, ⟨10,11,false,(799511/1000000)⟩]

def state1 : Box := [((69057/500000),(116811/200000)), ((55137/500000),(7313/31250)), ((504477/1000000),(777749/1000000)), ((169059/250000),(907/1000)), ((55137/500000),(114277/500000)), ((140169/200000),(121921/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8797/20000),(192381/250000)), ((148463/1000000),(487831/1000000)), ((322379/1000000),(627773/1000000)), ((199473/500000),(799511/1000000)), ((457459/500000),(1)), ((503489/1000000),(17983/25000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨11,10,false,(121393/200000)⟩, ⟨12,8,true,(454037/1000000)⟩,
   ⟨13,8,true,(233181/500000)⟩, ⟨14,10,true,(345303/1000000)⟩,
   ⟨15,11,true,(416929/1000000)⟩, ⟨16,9,false,(94753/200000)⟩,
   ⟨17,11,false,(396977/500000)⟩, ⟨18,1,false,(114277/500000)⟩]

def state2 : Box := [((69057/500000),(116811/200000)), ((55137/500000),(114277/500000)), ((504477/1000000),(777749/1000000)), ((169059/250000),(907/1000)), ((55137/500000),(114277/500000)), ((140169/200000),(121921/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((233181/500000),(192381/250000)), ((148463/1000000),(94753/200000)), ((345303/1000000),(121393/200000)), ((416929/1000000),(396977/500000)), ((457459/500000),(1)), ((503489/1000000),(17983/25000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨0,0,true,(139331/1000000)⟩, ⟨1,0,false,(284231/500000)⟩,
   ⟨1,1,true,(111239/1000000)⟩, ⟨2,4,true,(111239/1000000)⟩,
   ⟨3,2,true,(12689/25000)⟩, ⟨4,2,false,(192381/250000)⟩,
   ⟨4,3,true,(86543/125000)⟩, ⟨4,13,false,(143629/200000)⟩]

def state3 : Box := [((139331/1000000),(284231/500000)), ((111239/1000000),(114277/500000)), ((12689/25000),(192381/250000)), ((86543/125000),(907/1000)), ((111239/1000000),(114277/500000)), ((140169/200000),(121921/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((233181/500000),(192381/250000)), ((148463/1000000),(94753/200000)), ((345303/1000000),(121393/200000)), ((416929/1000000),(396977/500000)), ((457459/500000),(1)), ((503489/1000000),(143629/200000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨5,4,false,(226893/1000000)⟩, ⟨5,12,true,(57309/62500)⟩,
   ⟨5,13,true,(508577/1000000)⟩, ⟨6,5,true,(705427/1000000)⟩,
   ⟨7,5,false,(484999/500000)⟩, ⟨8,9,true,(18817/125000)⟩,
   ⟨9,8,false,(38329/50000)⟩, ⟨11,10,false,(302289/500000)⟩]

def state4 : Box := [((139331/1000000),(284231/500000)), ((111239/1000000),(114277/500000)), ((12689/25000),(192381/250000)), ((86543/125000),(907/1000)), ((111239/1000000),(226893/1000000)), ((705427/1000000),(484999/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((233181/500000),(38329/50000)), ((18817/125000),(94753/200000)), ((345303/1000000),(302289/500000)), ((416929/1000000),(396977/500000)), ((57309/62500),(1)), ((508577/1000000),(143629/200000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨12,8,true,(127633/250000)⟩, ⟨14,10,true,(69779/200000)⟩,
   ⟨15,11,true,(212637/500000)⟩, ⟨16,9,false,(93739/200000)⟩,
   ⟨17,11,false,(98641/125000)⟩, ⟨18,1,false,(226893/1000000)⟩,
   ⟨0,0,true,(35319/250000)⟩, ⟨1,0,false,(280057/500000)⟩]

def state5 : Box := [((35319/250000),(280057/500000)), ((111239/1000000),(226893/1000000)), ((12689/25000),(192381/250000)), ((86543/125000),(907/1000)), ((111239/1000000),(226893/1000000)), ((705427/1000000),(484999/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((127633/250000),(38329/50000)), ((18817/125000),(93739/200000)), ((69779/200000),(302289/500000)), ((212637/500000),(98641/125000)), ((57309/62500),(1)), ((508577/1000000),(143629/200000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨1,1,true,(5611/50000)⟩, ⟨2,4,true,(5611/50000)⟩,
   ⟨3,2,true,(509189/1000000)⟩, ⟨4,2,false,(38329/50000)⟩,
   ⟨4,3,true,(698059/1000000)⟩, ⟨4,13,false,(358759/500000)⟩,
   ⟨5,4,false,(113003/500000)⟩, ⟨5,12,true,(229589/250000)⟩]

def state6 : Box := [((35319/250000),(280057/500000)), ((5611/50000),(226893/1000000)), ((509189/1000000),(38329/50000)), ((698059/1000000),(907/1000)), ((5611/50000),(113003/500000)), ((705427/1000000),(484999/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((127633/250000),(38329/50000)), ((18817/125000),(93739/200000)), ((69779/200000),(302289/500000)), ((212637/500000),(98641/125000)), ((229589/250000),(1)), ((508577/1000000),(358759/500000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut :=
  [⟨5,13,true,(511851/1000000)⟩, ⟨6,5,true,(707647/1000000)⟩,
   ⟨7,5,false,(968011/1000000)⟩, ⟨8,9,true,(151439/1000000)⟩,
   ⟨9,3,true,(701853/1000000)⟩, ⟨9,8,false,(382323/500000)⟩,
   ⟨9,13,false,(358499/500000)⟩, ⟨11,10,false,(602969/1000000)⟩]

def state7 : Box := [((35319/250000),(280057/500000)), ((5611/50000),(226893/1000000)), ((509189/1000000),(38329/50000)), ((701853/1000000),(907/1000)), ((5611/50000),(113003/500000)), ((707647/1000000),(968011/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((127633/250000),(382323/500000)), ((151439/1000000),(93739/200000)), ((69779/200000),(602969/1000000)), ((212637/500000),(98641/125000)), ((229589/250000),(1)), ((511851/1000000),(358499/500000))]

theorem cuts7_checked : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut :=
  [⟨12,8,true,(524931/1000000)⟩, ⟨14,10,true,(14077/40000)⟩,
   ⟨15,11,true,(431557/1000000)⟩, ⟨16,9,false,(11623/25000)⟩,
   ⟨17,11,false,(393337/500000)⟩, ⟨18,1,false,(113003/500000)⟩]

def state8 : Box := [((35319/250000),(280057/500000)), ((5611/50000),(113003/500000)), ((509189/1000000),(38329/50000)), ((701853/1000000),(907/1000)), ((5611/50000),(113003/500000)), ((707647/1000000),(968011/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((524931/1000000),(382323/500000)), ((151439/1000000),(11623/25000)), ((14077/40000),(602969/1000000)), ((431557/1000000),(393337/500000)), ((229589/250000),(1)), ((511851/1000000),(358499/500000))]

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

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage1.Coordinates
