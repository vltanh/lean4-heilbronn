module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context54
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage149Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage149Areas

/-! The coordinate refinements of stage 150 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage150Coordinates

open Cover IntervalCertificate SignTrace
open LowerUpperPairSide (physical pointAt cloud)
open OneCorner.Pentagon (triangleCost quadCost σ)
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def initial : Box := [((63981/500000),(536001/1000000)),
    ((107033/1000000),(349/1000)),
    ((108743/200000),(833809/1000000)),
    ((430143/1000000),(687559/1000000)),
    ((107033/1000000),(127601/250000)),
    ((650033/1000000),(249213/250000)),
    ((154107/500000),(277847/500000)),
    ((110481/500000),(91001/200000)),
    ((152779/200000),(1)),
    ((63981/500000),(5631/15625)),
    ((596629/1000000),(1)),
    ((205203/250000),(1)),
    ((43343/100000),(101041/125000)),
    ((656607/1000000),(895853/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage149Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor9 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-76869/200000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage149Areas.bound1448 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor10 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-32719/100000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage149Areas.bound1297 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor11 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-1059/3125),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage149Areas.bound1407 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-167159/1000000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage149Areas.bound1175 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6,
    factor7,
    factor8,
    factor9,
    factor10,
    factor11,
    factor12]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    factor5_nonneg S ht hbox hs,
    factor6_nonneg S ht hbox hs,
    factor7_nonneg S ht hbox hs,
    factor8_nonneg S ht hbox hs,
    factor9_nonneg S ht hbox hs,
    factor10_nonneg S ht hbox hs,
    factor11_nonneg S ht hbox hs,
    factor12_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨2,6,true,(61643/200000)⟩,
    ⟨9,0,false,(267951/500000)⟩,
    ⟨10,3,true,(430193/1000000)⟩,
    ⟨10,9,false,(360369/1000000)⟩,
    ⟨11,7,false,(454919/1000000)⟩,
    ⟨12,12,false,(808313/1000000)⟩,
    ⟨5,4,false,(510361/1000000)⟩,
    ⟨5,10,true,(9323/15625)⟩]

def state0 : Box := [((63981/500000),(267951/500000)),
    ((107033/1000000),(349/1000)),
    ((108743/200000),(833809/1000000)),
    ((430193/1000000),(687559/1000000)),
    ((107033/1000000),(510361/1000000)),
    ((650033/1000000),(249213/250000)),
    ((61643/200000),(277847/500000)),
    ((110481/500000),(454919/1000000)),
    ((152779/200000),(1)),
    ((63981/500000),(360369/1000000)),
    ((9323/15625),(1)),
    ((205203/250000),(1)),
    ((43343/100000),(808313/1000000)),
    ((656607/1000000),(895853/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨6,12,true,(433459/1000000)⟩,
    ⟨6,13,true,(41041/62500)⟩,
    ⟨7,5,false,(249209/250000)⟩,
    ⟨8,2,true,(135931/250000)⟩,
    ⟨9,0,false,(267943/500000)⟩,
    ⟨10,3,true,(215099/500000)⟩,
    ⟨11,7,false,(7108/15625)⟩,
    ⟨0,1,true,(21407/200000)⟩]

def state1 : Box := [((63981/500000),(267943/500000)),
    ((21407/200000),(349/1000)),
    ((135931/250000),(833809/1000000)),
    ((215099/500000),(687559/1000000)),
    ((107033/1000000),(510361/1000000)),
    ((650033/1000000),(249209/250000)),
    ((61643/200000),(277847/500000)),
    ((110481/500000),(7108/15625)),
    ((152779/200000),(1)),
    ((63981/500000),(360369/1000000)),
    ((9323/15625),(1)),
    ((205203/250000),(1)),
    ((433459/1000000),(808313/1000000)),
    ((41041/62500),(895853/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨1,4,true,(21407/200000)⟩,
    ⟨2,6,true,(154113/500000)⟩,
    ⟨3,8,true,(381951/500000)⟩,
    ⟨4,6,false,(555689/1000000)⟩,
    ⟨5,3,false,(343779/500000)⟩,
    ⟨5,4,false,(510357/1000000)⟩,
    ⟨5,10,true,(298339/500000)⟩,
    ⟨6,12,true,(433463/1000000)⟩]

def state2 : Box := [((63981/500000),(267943/500000)),
    ((21407/200000),(349/1000)),
    ((135931/250000),(833809/1000000)),
    ((215099/500000),(343779/500000)),
    ((21407/200000),(510357/1000000)),
    ((650033/1000000),(249209/250000)),
    ((154113/500000),(555689/1000000)),
    ((110481/500000),(7108/15625)),
    ((381951/500000),(1)),
    ((63981/500000),(360369/1000000)),
    ((298339/500000),(1)),
    ((205203/250000),(1)),
    ((433463/1000000),(808313/1000000)),
    ((41041/62500),(895853/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨6,13,true,(656661/1000000)⟩,
    ⟨7,5,false,(199367/200000)⟩,
    ⟨9,0,false,(107177/200000)⟩,
    ⟨10,3,true,(430199/1000000)⟩,
    ⟨10,9,false,(22523/62500)⟩,
    ⟨11,7,false,(454909/1000000)⟩,
    ⟨2,6,true,(308227/1000000)⟩,
    ⟨3,8,true,(763903/1000000)⟩]

def state3 : Box := [((63981/500000),(107177/200000)),
    ((21407/200000),(349/1000)),
    ((135931/250000),(833809/1000000)),
    ((430199/1000000),(343779/500000)),
    ((21407/200000),(510357/1000000)),
    ((650033/1000000),(199367/200000)),
    ((308227/1000000),(555689/1000000)),
    ((110481/500000),(454909/1000000)),
    ((763903/1000000),(1)),
    ((63981/500000),(22523/62500)),
    ((298339/500000),(1)),
    ((205203/250000),(1)),
    ((433463/1000000),(808313/1000000)),
    ((656661/1000000),(895853/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨5,4,false,(127589/250000)⟩,
    ⟨5,10,true,(596679/1000000)⟩,
    ⟨6,12,true,(54183/125000)⟩,
    ⟨7,5,false,(498417/500000)⟩,
    ⟨8,2,true,(21749/40000)⟩,
    ⟨9,0,false,(133971/250000)⟩,
    ⟨10,3,true,(2151/5000)⟩,
    ⟨3,8,true,(11936/15625)⟩]

def state4 : Box := [((63981/500000),(133971/250000)),
    ((21407/200000),(349/1000)),
    ((21749/40000),(833809/1000000)),
    ((2151/5000),(343779/500000)),
    ((21407/200000),(127589/250000)),
    ((650033/1000000),(498417/500000)),
    ((308227/1000000),(555689/1000000)),
    ((110481/500000),(454909/1000000)),
    ((11936/15625),(1)),
    ((63981/500000),(22523/62500)),
    ((596679/1000000),(1)),
    ((205203/250000),(1)),
    ((54183/125000),(808313/1000000)),
    ((656661/1000000),(895853/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨5,4,false,(102071/200000)⟩,
    ⟨5,10,true,(14917/25000)⟩,
    ⟨6,13,true,(328331/500000)⟩]

def state5 : Box := [((63981/500000),(133971/250000)),
    ((21407/200000),(349/1000)),
    ((21749/40000),(833809/1000000)),
    ((2151/5000),(343779/500000)),
    ((21407/200000),(102071/200000)),
    ((650033/1000000),(498417/500000)),
    ((308227/1000000),(555689/1000000)),
    ((110481/500000),(454909/1000000)),
    ((11936/15625),(1)),
    ((63981/500000),(22523/62500)),
    ((14917/25000),(1)),
    ((205203/250000),(1)),
    ((54183/125000),(808313/1000000)),
    ((328331/500000),(895853/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def final : Box := state5

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds initial phys := by
  have hs := Context54.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hc : Context54.given.all (Context54.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage149Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds final phys := by
  have hs := Context54.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  exact h6

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage150Coordinates
