module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context44
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage119Coordinates

/-! The coordinate refinements of stage 120 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage120Coordinates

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

def initial : Box := [((3197/25000),(332709/500000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((17159/125000),(556689/1000000)),
    ((2761/12500),(292411/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(377839/1000000)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage119Coordinates.final = initial := by decide +kernel


def factors : List Polynomial := []

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context44.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  exact List.forall_mem_nil _


def final : Box := initial

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context44.given) : Box.Holds initial phys := by
  have hs := Context44.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context44.given := by
    have hc : Context44.given.all (Context44.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage119Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context44.given) : Box.Holds final phys := by
  have hs := Context44.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven

  exact h0

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage120Coordinates
