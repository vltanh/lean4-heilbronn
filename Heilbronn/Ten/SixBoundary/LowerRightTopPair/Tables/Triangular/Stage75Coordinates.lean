module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context26
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage74Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage74Areas

/-! The coordinate refinements of stage 75 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage75Coordinates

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

def initial : Box := [((33263/250000),(118459/200000)),
    ((13409/125000),(349/1000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((24309/200000),(76547/200000)),
    ((32201/100000),(733897/1000000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((638837/1000000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage74Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-326437/1000000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context26.given := by
    have hn : Context26.given.all (Context26.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage74Areas.bound1190 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor1 : Polynomial := [((-1),[6,13]),
    ((1),[0,6]),
    ((1),[7,12]),
    ((-1),[0,12]),
    ((-23461/250000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context26.given := by
    have hn : Context26.given.all (Context26.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage74Areas.bound1187 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factors : List Polynomial := [factor0,
    factor1]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,false,(580331/1000000)⟩,
    ⟨1,7,true,(161507/500000)⟩]

def state0 : Box := [((33263/250000),(580331/1000000)),
    ((13409/125000),(349/1000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((24309/200000),(76547/200000)),
    ((161507/500000),(733897/1000000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((638837/1000000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def final : Box := state0

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context26.given) : Box.Holds initial phys := by
  have hs := Context26.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context26.given := by
    have hc : Context26.given.all (Context26.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage74Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context26.given) : Box.Holds final phys := by
  have hs := Context26.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  exact h1

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage75Coordinates
