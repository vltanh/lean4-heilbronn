module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context10
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage27Coordinates

/-! The coordinate refinements of stage 28 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage28Coordinates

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

def initial : Box := [((28319/125000),(112393/200000)),
    ((1503/12500),(355463/1000000)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((1503/12500),(355463/1000000)),
    ((344097/500000),(1)),
    ((254953/1000000),(547093/1000000)),
    ((9363/50000),(421069/1000000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((573577/1000000),(23879/25000)),
    ((116501/200000),(853863/1000000)),
    ((342997/1000000),(378313/500000)),
    ((137643/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true false false true) Stage27Coordinates.final = initial := by decide +kernel


def factors : List Polynomial := []

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  exact List.forall_mem_nil _


def final : Box := initial

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context10.given) : Box.Holds initial phys := by
  have hs := Context10.facts_hold S ht hgiven
  have hstart := S.coarse_box true false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context10.given := by
    have hc : Context10.given.all (Context10.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage27Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context10.given) : Box.Holds final phys := by
  have hs := Context10.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven

  exact h0

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage28Coordinates
