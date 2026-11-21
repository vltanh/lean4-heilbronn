module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context23
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage70Coordinates

/-! The coordinate refinements of stage 71 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage71Coordinates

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

def initial : Box := [((33969/250000),(262341/500000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((200623/1000000),(111241/250000)),
    ((320811/1000000),(39331/62500)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((523169/1000000),(194229/200000)),
    ((70941/125000),(429739/500000)),
    ((64533/200000),(769437/1000000)),
    ((730521/1000000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage70Coordinates.final = initial := by decide +kernel


def factors : List Polynomial := []

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  exact List.forall_mem_nil _


def final : Box := initial

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context23.given) : Box.Holds initial phys := by
  have hs := Context23.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context23.given := by
    have hc : Context23.given.all (Context23.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage70Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context23.given) : Box.Holds final phys := by
  have hs := Context23.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven

  exact h0

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage71Coordinates
