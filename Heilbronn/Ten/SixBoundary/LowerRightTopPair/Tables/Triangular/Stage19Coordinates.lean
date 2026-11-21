module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context8
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage18Coordinates

/-! The coordinate refinements of stage 19 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage19Coordinates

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

def initial : Box := [((33263/250000),(56847/100000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((33867/250000),(75563/200000)),
    ((66119/250000),(604107/1000000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((298937/500000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage18Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,false,(113687/200000)⟩,
    ⟨0,7,true,(264477/1000000)⟩,
    ⟨1,7,false,(604093/1000000)⟩,
    ⟨2,6,false,(377813/1000000)⟩,
    ⟨3,6,true,(135469/1000000)⟩,
    ⟨0,0,false,(142103/250000)⟩,
    ⟨1,7,false,(604083/1000000)⟩,
    ⟨2,6,false,(94453/250000)⟩]

def state0 : Box := [((33263/250000),(142103/250000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((135469/1000000),(94453/250000)),
    ((264477/1000000),(604083/1000000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((298937/500000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨3,6,true,(13547/100000)⟩,
    ⟨0,0,false,(142099/250000)⟩,
    ⟨1,7,false,(604077/1000000)⟩,
    ⟨2,6,false,(377811/1000000)⟩,
    ⟨3,6,true,(135471/1000000)⟩,
    ⟨0,0,false,(284193/500000)⟩,
    ⟨0,7,true,(132239/500000)⟩,
    ⟨1,7,false,(604073/1000000)⟩]

def state1 : Box := [((33263/250000),(284193/500000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((135471/1000000),(377811/1000000)),
    ((132239/500000),(604073/1000000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((298937/500000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨0,0,false,(568379/1000000)⟩,
    ⟨1,7,false,(60407/100000)⟩,
    ⟨2,6,false,(37781/100000)⟩,
    ⟨3,6,true,(8467/62500)⟩,
    ⟨0,0,false,(284187/500000)⟩,
    ⟨1,7,false,(151017/250000)⟩]

def state2 : Box := [((33263/250000),(284187/500000)),
    ((13409/125000),(393187/1000000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((8467/62500),(37781/100000)),
    ((132239/500000),(151017/250000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((298937/500000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def final : Box := state2

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds initial phys := by
  have hs := Context8.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hc : Context8.given.all (Context8.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage18Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds final phys := by
  have hs := Context8.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  exact h3

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage19Coordinates
