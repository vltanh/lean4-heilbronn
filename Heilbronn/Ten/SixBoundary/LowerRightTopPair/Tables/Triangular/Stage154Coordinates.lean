module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context54
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage153Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage153Areas

/-! The coordinate refinements of stage 154 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage154Coordinates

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

def initial : Box := [((63981/500000),(535839/1000000)),
    ((26759/250000),(349/1000)),
    ((543729/1000000),(833809/1000000)),
    ((215111/500000),(343779/500000)),
    ((26759/250000),(7974/15625)),
    ((650033/1000000),(996827/1000000)),
    ((308233/1000000),(555687/1000000)),
    ((110481/500000),(56859/125000)),
    ((763907/1000000),(1)),
    ((63981/500000),(180181/500000)),
    ((5967/10000),(1)),
    ((205203/250000),(1)),
    ((216739/500000),(808307/1000000)),
    ((164171/250000),(895853/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage153Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-384377/1000000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage153Areas.bound303 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor2 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-81799/250000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage153Areas.bound36 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor3 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-338897/1000000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage153Areas.bound264 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,0,false,(267919/500000)⟩,
    ⟨2,3,true,(430223/1000000)⟩,
    ⟨3,7,false,(45487/100000)⟩,
    ⟨0,4,false,(102067/200000)⟩,
    ⟨0,10,true,(596701/1000000)⟩]

def state0 : Box := [((63981/500000),(267919/500000)),
    ((26759/250000),(349/1000)),
    ((543729/1000000),(833809/1000000)),
    ((430223/1000000),(343779/500000)),
    ((26759/250000),(102067/200000)),
    ((650033/1000000),(996827/1000000)),
    ((308233/1000000),(555687/1000000)),
    ((110481/500000),(45487/100000)),
    ((763907/1000000),(1)),
    ((63981/500000),(180181/500000)),
    ((596701/1000000),(1)),
    ((205203/250000),(1)),
    ((216739/500000),(808307/1000000)),
    ((164171/250000),(895853/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def final : Box := state0

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds initial phys := by
  have hs := Context54.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hc : Context54.given.all (Context54.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage153Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds final phys := by
  have hs := Context54.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  exact h1

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage154Coordinates
