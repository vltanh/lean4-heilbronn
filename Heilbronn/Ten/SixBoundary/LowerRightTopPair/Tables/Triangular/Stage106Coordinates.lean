module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context39
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage105Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage105Areas

/-! The coordinate refinements of stage 106 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage106Coordinates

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

def initial : Box := [((169771/1000000),(158079/250000)),
    ((112017/1000000),(349/1000)),
    ((135501/250000),(416489/500000)),
    ((209463/500000),(137161/200000)),
    ((112017/1000000),(103971/200000)),
    ((325341/500000),(1)),
    ((280547/1000000),(38059/62500)),
    ((39327/250000),(99471/200000)),
    ((190939/250000),(1)),
    ((64497/500000),(482747/1000000)),
    ((296081/500000),(1)),
    ((733121/1000000),(1)),
    ((27007/62500),(52497/62500)),
    ((628389/1000000),(895269/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage105Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-153273/500000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context38.given := by
    have hn : Context38.given.all (Context39.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage105Areas.bound422 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factors : List Polynomial := [factor0,
    factor1]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,0,false,(157997/250000)⟩,
    ⟨0,7,false,(497119/1000000)⟩]

def state0 : Box := [((169771/1000000),(157997/250000)),
    ((112017/1000000),(349/1000)),
    ((135501/250000),(416489/500000)),
    ((209463/500000),(137161/200000)),
    ((112017/1000000),(103971/200000)),
    ((325341/500000),(1)),
    ((280547/1000000),(38059/62500)),
    ((39327/250000),(497119/1000000)),
    ((190939/250000),(1)),
    ((64497/500000),(482747/1000000)),
    ((296081/500000),(1)),
    ((733121/1000000),(1)),
    ((27007/62500),(52497/62500)),
    ((628389/1000000),(895269/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def final : Box := state0

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context39.given) : Box.Holds initial phys := by
  have hs := Context39.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context38.given := by
    have hc : Context38.given.all (Context39.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage105Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context39.given) : Box.Holds final phys := by
  have hs := Context39.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  exact h1

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage106Coordinates
