module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRpppmm

/-! The scalar contradiction of the AB/EF route Rpppmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmmpm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17017029629/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((10080118099/137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-19169819861/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((27459256909/440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-154689153/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-162750709/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1465211373/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-28966786719/440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((26456086857/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (6,8,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,4,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8584151379/25000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨34, true, (197619237/625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (77979120507/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((77979120507/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (219961273/440000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((219961273/440000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (419988319/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((419988319/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (1724531037/3437500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((1724531037/3437500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (86908937327/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((86908937327/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (821840859/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((821840859/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (629178210873/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((629178210873/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (5083934969/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((5083934969/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (20645771637/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((20645771637/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (10649824243/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((10649824243/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (5443245371/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((5443245371/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (67949375909/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((67949375909/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (58354542029/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((58354542029/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (52937752401/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((52937752401/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (36661/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((36661/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (629311071473/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((629311071473/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (3177445531/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((3177445531/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (86671/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((86671/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (3096001193301/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((3096001193301/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (3100700139201/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((3100700139201/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (13047290001/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13047290001/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (739975193/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-739975193/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (380011681/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-380011681/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (8584151379/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-8584151379/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3910138141/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3910138141/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (197619237/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-197619237/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (-1,[579, 34]), (1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(-1,[467, 359]), (1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C71.terms (by
      have h := p.upper_area.1
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 57, 60, 58, 9], ⟨234, true, (111243/1000000)⟩⟩, ⟨.polynomial 1, [0, 52, 63, 57, 13], ⟨239, true, (62507/500000)⟩⟩, ⟨.polynomial 2, [60, 50, 58, 54, 10], ⟨246, true, (158203/1000000)⟩⟩, ⟨.polynomial 3, [78, 44, 76, 47, 22], ⟨356, true, (142551/1000000)⟩⟩, ⟨.polynomial 4, [78, 46, 76, 48, 24], ⟨138, true, (121131/500000)⟩⟩, ⟨.polynomial 5, [67, 47, 65, 49, 9], ⟨235, true, (176643/1000000)⟩⟩, ⟨.polynomial 6, [85, 42, 75, 64, 22], ⟨247, true, (123413/1000000)⟩⟩, ⟨.polynomial 7, [6, 42, 65, 52, 13], ⟨248, true, (4399/40000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (4399/40000)⟩, ⟨247, true, (123413/1000000)⟩, ⟨235, true, (176643/1000000)⟩, ⟨138, true, (121131/500000)⟩, ⟨356, true, (142551/1000000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨239, true, (62507/500000)⟩, ⟨234, true, (111243/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [83, 36, 75, 51, 13], ⟨57, true, (289/2000)⟩⟩, ⟨.polynomial 9, [68, 38, 64, 47, 11], ⟨259, true, (441/4000)⟩⟩, ⟨.polynomial 10, [57, 39, 54, 48, 12], ⟨359, true, (66659/500000)⟩⟩, ⟨.polynomial 11, [55, 39, 54, 41, 16], ⟨157, true, (139511/1000000)⟩⟩, ⟨.polynomial 12, [86, 47, 83, 7, 18], ⟨18, true, (83669/500000)⟩⟩, ⟨.polynomial 13, [71, 42, 64, 53, 23], ⟨149, true, (122233/1000000)⟩⟩, ⟨.polynomial 14, [86, 49, 1, 59, 18], ⟨48, true, (135367/1000000)⟩⟩, ⟨.polynomial 15, [67, 83, 63, 86, 66, 85, 39], ⟨169, true, (112813/1000000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (112813/1000000)⟩, ⟨48, true, (135367/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨18, true, (83669/500000)⟩, ⟨157, true, (139511/1000000)⟩, ⟨359, true, (66659/500000)⟩, ⟨259, true, (441/4000)⟩, ⟨57, true, (289/2000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 1, 44, 92, 58, 85, 33], ⟨378, true, (49233/500000)⟩⟩, ⟨.polynomial 17, [60, 85, 44, 93, 6, 86, 34], ⟨379, true, (9819/100000)⟩⟩, ⟨.polynomial 18, [76, 81, 53, 95, 10, 83, 27], ⟨46, true, (123817/1000000)⟩⟩, ⟨.polynomial 19, [63, 82, 49, 92, 61, 84, 23], ⟨56, true, (139039/1000000)⟩⟩, ⟨.polynomial 20, [64, 13, 8, 19, 63, 78, 33], ⟨137, true, (637/3125)⟩⟩, ⟨.polynomial 21, [94, 74, 84, 15, 93, 75, 44], ⟨368, true, (99017/1000000)⟩⟩, ⟨.polynomial 22, [3, 73, 55, 100, 90, 74, 34], ⟨69, true, (397/4000)⟩⟩, ⟨.polynomial 23, [67, 71, 52, 84, 12, 75, 26], ⟨256, true, (47167/500000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (47167/500000)⟩, ⟨69, true, (397/4000)⟩, ⟨368, true, (99017/1000000)⟩, ⟨137, true, (637/3125)⟩, ⟨56, true, (139039/1000000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨379, true, (9819/100000)⟩, ⟨378, true, (49233/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 67, 60, 99, 93, 68, 31], ⟨17, true, (221561/1000000)⟩⟩, ⟨.polynomial 25, [94, 67, 57, 100, 10, 68, 32], ⟨78, true, (1011/6250)⟩⟩, ⟨.polynomial 26, [95, 15, 57, 101, 94, 69, 33], ⟨79, true, (80699/500000)⟩⟩, ⟨.polynomial 27, [64, 70, 61, 71, 63, 23, 34], ⟨167, true, (158271/1000000)⟩⟩, ⟨.polynomial 28, [62, 17, 59, 24, 61, 71, 35], ⟨679, true, (24527/250000)⟩⟩, ⟨.polynomial 29, [104, 61, 71, 98, 101, 68, 44], ⟨347, true, (116221/1000000)⟩⟩, ⟨.polynomial 30, [29, 18, 88, 73, 92, 69, 36], ⟨257, true, (15247/125000)⟩⟩, ⟨.polynomial 31, [30, 3, 77, 81, 93, 65, 43], ⟨367, true, (25183/250000)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (25183/250000)⟩, ⟨257, true, (15247/125000)⟩, ⟨347, true, (116221/1000000)⟩, ⟨679, true, (24527/250000)⟩, ⟨167, true, (158271/1000000)⟩, ⟨79, true, (80699/500000)⟩, ⟨78, true, (1011/6250)⟩, ⟨17, true, (221561/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [31, 16, 78, 80, 94, 65, 44], ⟨369, true, (154511/1000000)⟩⟩, ⟨.polynomial 33, [32, 58, 91, 15, 95, 64, 39], ⟨279, true, (120167/1000000)⟩⟩, ⟨.polynomial 34, [111, 15, 31], ⟨24, true, (18751/50000)⟩⟩, ⟨.polynomial 35, [108, 99, 3], ⟨37, true, (71683/250000)⟩⟩, ⟨.polynomial 36, [109, 99, 14], ⟨38, true, (285017/1000000)⟩⟩, ⟨.polynomial 37, [110, 14, 4], ⟨39, true, (346761/1000000)⟩⟩, ⟨.polynomial 38, [107, 13, 74], ⟨14, true, (407561/1000000)⟩⟩, ⟨.polynomial 39, [108, 12, 70], ⟨49, true, (173699/500000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (173699/500000)⟩, ⟨14, true, (407561/1000000)⟩, ⟨39, true, (346761/1000000)⟩, ⟨38, true, (285017/1000000)⟩, ⟨37, true, (71683/250000)⟩, ⟨24, true, (18751/50000)⟩, ⟨279, true, (120167/1000000)⟩, ⟨369, true, (154511/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [31, 14, 68], ⟨58, true, (19963/50000)⟩⟩, ⟨.polynomial 41, [53, 34, 77], ⟨127, false, (654507/1000000)⟩⟩, ⟨.polynomial 42, [35, 8, 73], ⟨249, true, (16829/50000)⟩⟩, ⟨.polynomial 43, [95, 93, 15], ⟨127, true, (344271/1000000)⟩⟩, ⟨.polynomial 44, [96, 92, 28], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 45, [15, 88, 84], ⟨345, true, (302221/1000000)⟩⟩, ⟨.polynomial 46, [16, 28, 77], ⟨349, true, (307411/1000000)⟩⟩, ⟨.polynomial 47, [90, 30, 75], ⟨358, true, (142233/500000)⟩⟩]
def state5 : List Endpoint := [⟨358, true, (142233/500000)⟩, ⟨349, true, (307411/1000000)⟩, ⟨345, true, (302221/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨127, true, (344271/1000000)⟩, ⟨249, true, (16829/50000)⟩, ⟨127, false, (654507/1000000)⟩, ⟨58, true, (19963/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨358, true, (142233/500000)⟩, ⟨349, true, (307411/1000000)⟩, ⟨345, true, (302221/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨127, true, (344271/1000000)⟩, ⟨249, true, (16829/50000)⟩, ⟨127, false, (654507/1000000)⟩, ⟨58, true, (19963/50000)⟩, ⟨49, true, (173699/500000)⟩, ⟨14, true, (407561/1000000)⟩, ⟨39, true, (346761/1000000)⟩, ⟨38, true, (285017/1000000)⟩, ⟨37, true, (71683/250000)⟩, ⟨24, true, (18751/50000)⟩, ⟨369, true, (154511/1000000)⟩, ⟨257, true, (15247/125000)⟩, ⟨347, true, (116221/1000000)⟩, ⟨679, true, (24527/250000)⟩, ⟨78, true, (1011/6250)⟩, ⟨17, true, (221561/1000000)⟩, ⟨256, true, (47167/500000)⟩, ⟨69, true, (397/4000)⟩, ⟨137, true, (637/3125)⟩, ⟨56, true, (139039/1000000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨379, true, (9819/100000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨157, true, (139511/1000000)⟩, ⟨359, true, (66659/500000)⟩, ⟨259, true, (441/4000)⟩, ⟨57, true, (289/2000)⟩, ⟨248, true, (4399/40000)⟩, ⟨247, true, (123413/1000000)⟩, ⟨235, true, (176643/1000000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨239, true, (62507/500000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 34, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 76, 77, 79, 80, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 100, 106, 108, 109, 110, 111, 113, 114, 117, 121, 122, 123, 125, 126, 128] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [66, 64, 17], ⟨469, true, (71027/250000)⟩⟩, ⟨.polynomial 49, [28, 63, 62], ⟨158, true, (325511/1000000)⟩⟩, ⟨.polynomial 50, [11, 56], ⟨15, true, (66333/500000)⟩⟩, ⟨.polynomial 51, [86, 9], ⟨237, true, (50249/500000)⟩⟩, ⟨.polynomial 52, [6], ⟨135, false, (697779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [64, 25, 28, 96, 16, 86, 5], ⟨368, true, (72529/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 84, 90, 97, 15, 86, 73], ⟨146, true, (368667/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 85, 91, 98, 94, 39, 72], ⟨467, true, (98017/1000000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (98017/1000000)⟩, ⟨146, true, (368667/1000000)⟩, ⟨368, true, (72529/500000)⟩, ⟨135, false, (697779/1000000)⟩, ⟨237, true, (50249/500000)⟩, ⟨15, true, (66333/500000)⟩, ⟨158, true, (325511/1000000)⟩, ⟨469, true, (71027/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [65, 85, 29, 99, 98, 41, 36], ⟨356, true, (201619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [66, 86, 30, 100, 21, 5, 34], ⟨367, true, (64873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [65, 4, 94, 98, 100, 17], ⟨56, true, (146263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 5, 95, 99, 8, 85, 9], ⟨156, true, (219433/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [66, 82, 42, 99, 23, 87, 12], ⟨378, true, (72343/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [66, 81, 32, 100, 26, 93], ⟨247, true, (16949/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 86, 93, 96, 43, 42, 77], ⟨569, true, (51087/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [64, 8, 94, 49, 18, 41], ⟨169, true, (69771/500000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (69771/500000)⟩, ⟨569, true, (51087/500000)⟩, ⟨247, true, (16949/125000)⟩, ⟨378, true, (72343/500000)⟩, ⟨156, true, (219433/1000000)⟩, ⟨56, true, (146263/1000000)⟩, ⟨367, true, (64873/500000)⟩, ⟨356, true, (201619/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 84, 20, 2, 45, 85, 79], ⟨579, true, (47421/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [62, 1, 94, 96, 97, 22], ⟨246, true, (33513/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [63, 2, 95, 97, 54, 94, 19], ⟨346, true, (40457/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 3, 96, 98, 68, 45], ⟨146, false, (113567/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 4, 97, 99, 35, 47, 3], ⟨567, true, (27181/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [65, 91, 94, 37, 31, 29, 107], ⟨79, true, (182849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 92, 95, 38, 104, 4, 42], ⟨267, true, (53239/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [67, 93, 96, 39, 58, 28, 52], ⟨279, true, (76439/500000)⟩⟩]
def state8 : List Endpoint := [⟨279, true, (76439/500000)⟩, ⟨267, true, (53239/500000)⟩, ⟨79, true, (182849/1000000)⟩, ⟨567, true, (27181/250000)⟩, ⟨146, false, (113567/200000)⟩, ⟨346, true, (40457/200000)⟩, ⟨246, true, (33513/200000)⟩, ⟨579, true, (47421/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨279, true, (76439/500000)⟩, ⟨267, true, (53239/500000)⟩, ⟨79, true, (182849/1000000)⟩, ⟨567, true, (27181/250000)⟩, ⟨146, false, (113567/200000)⟩, ⟨346, true, (40457/200000)⟩, ⟨246, true, (33513/200000)⟩, ⟨169, true, (69771/500000)⟩, ⟨569, true, (51087/500000)⟩, ⟨378, true, (72343/500000)⟩, ⟨156, true, (219433/1000000)⟩, ⟨56, true, (146263/1000000)⟩, ⟨367, true, (64873/500000)⟩, ⟨356, true, (201619/1000000)⟩, ⟨467, true, (98017/1000000)⟩, ⟨146, true, (368667/1000000)⟩, ⟨368, true, (72529/500000)⟩, ⟨135, false, (697779/1000000)⟩, ⟨158, true, (325511/1000000)⟩, ⟨469, true, (71027/250000)⟩, ⟨345, true, (302221/1000000)⟩, ⟨58, true, (19963/50000)⟩, ⟨14, true, (407561/1000000)⟩, ⟨369, true, (154511/1000000)⟩, ⟨257, true, (15247/125000)⟩, ⟨347, true, (116221/1000000)⟩, ⟨78, true, (1011/6250)⟩, ⟨256, true, (47167/500000)⟩, ⟨137, true, (637/3125)⟩, ⟨46, true, (123817/1000000)⟩, ⟨359, true, (66659/500000)⟩, ⟨248, true, (4399/40000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 31, 33, 38, 39, 40, 42, 44, 46, 48, 52, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [40, 62, 65, 25, 64, 15, 10], ⟨167, true, (84839/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [41, 63, 66, 26, 24, 20, 9], ⟨679, true, (35899/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [41, 62, 30, 27, 32, 63, 58], ⟨579, true, (48657/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [41, 58, 12, 68, 84, 24], ⟨57, true, (166793/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [42, 59, 13, 69, 70, 22], ⟨157, true, (148133/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [9, 4, 19, 65, 37, 79, 78], ⟨237, true, (130557/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [10, 5, 20, 66, 77, 12], ⟨247, true, (73619/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [40, 61, 62, 2, 18, 83, 82], ⟨67, true, (12419/125000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (12419/125000)⟩, ⟨247, true, (73619/500000)⟩, ⟨237, true, (130557/1000000)⟩, ⟨157, true, (148133/1000000)⟩, ⟨57, true, (166793/1000000)⟩, ⟨579, true, (48657/500000)⟩, ⟨679, true, (35899/250000)⟩, ⟨167, true, (84839/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [9, 22], ⟨124, true, (142269/200000)⟩⟩, ⟨.polynomial 54, [88, 38, 14], ⟨34, true, (209551/500000)⟩⟩, ⟨.polynomial 55, [89, 2, 22], ⟨37, true, (161049/500000)⟩⟩, ⟨.polynomial 56, [90, 86, 27], ⟨38, true, (165529/500000)⟩⟩, ⟨.polynomial 57, [90, 14, 69], ⟨49, true, (368849/1000000)⟩⟩, ⟨.polynomial 58, [9, 39, 68], ⟨58, true, (421553/1000000)⟩⟩, ⟨.polynomial 59, [7, 38, 76], ⟨245, true, (181107/500000)⟩⟩, ⟨.polynomial 60, [8, 15, 72], ⟨249, true, (98279/250000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (98279/250000)⟩, ⟨245, true, (181107/500000)⟩, ⟨58, true, (421553/1000000)⟩, ⟨49, true, (368849/1000000)⟩, ⟨38, true, (165529/500000)⟩, ⟨37, true, (161049/500000)⟩, ⟨34, true, (209551/500000)⟩, ⟨124, true, (142269/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [43, 86, 26], ⟨125, true, (406767/1000000)⟩⟩, ⟨.polynomial 62, [87, 86, 24], ⟨129, true, (162771/500000)⟩⟩, ⟨.polynomial 63, [83, 27, 73], ⟨358, true, (165343/500000)⟩⟩, ⟨.polynomial 64, [81, 33, 22], ⟨456, true, (299741/1000000)⟩⟩, ⟨.polynomial 65, [34, 77, 18], ⟨469, true, (334613/1000000)⟩⟩, ⟨.polynomial 66, [16, 76, 75], ⟨158, true, (334133/1000000)⟩⟩, ⟨.polynomial 0, [96, 53, 94, 13, 64], ⟨234, true, (119049/1000000)⟩⟩, ⟨.polynomial 1, [0, 5, 97, 7, 68], ⟨239, true, (85217/500000)⟩⟩]
def state11 : List Endpoint := [⟨239, true, (85217/500000)⟩, ⟨234, true, (119049/1000000)⟩, ⟨158, true, (334133/1000000)⟩, ⟨469, true, (334613/1000000)⟩, ⟨456, true, (299741/1000000)⟩, ⟨358, true, (165343/500000)⟩, ⟨129, true, (162771/500000)⟩, ⟨125, true, (406767/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [15, 93, 8, 94, 65], ⟨246, true, (179577/1000000)⟩⟩, ⟨.polynomial 4, [105, 6, 13, 91, 74], ⟨138, true, (57469/200000)⟩⟩, ⟨.polynomial 5, [100, 7, 98, 92, 63], ⟨235, true, (197543/1000000)⟩⟩, ⟨.polynomial 67, [17, 86, 49, 94, 66], ⟨48, true, (35631/200000)⟩⟩, ⟨.polynomial 7, [5, 87, 19, 95, 67], ⟨248, true, (114337/1000000)⟩⟩, ⟨.polynomial 68, [20, 43, 4, 89, 33], ⟨247, true, (761/5000)⟩⟩, ⟨.polynomial 8, [111, 85, 16, 95, 68], ⟨57, true, (85463/500000)⟩⟩, ⟨.polynomial 9, [16, 87, 14, 92, 66], ⟨259, true, (136223/1000000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (136223/1000000)⟩, ⟨57, true, (85463/500000)⟩, ⟨247, true, (761/5000)⟩, ⟨248, true, (114337/1000000)⟩, ⟨48, true, (35631/200000)⟩, ⟨235, true, (197543/1000000)⟩, ⟨138, true, (57469/200000)⟩, ⟨246, true, (179577/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨259, true, (136223/1000000)⟩, ⟨57, true, (85463/500000)⟩, ⟨247, true, (761/5000)⟩, ⟨248, true, (114337/1000000)⟩, ⟨48, true, (35631/200000)⟩, ⟨235, true, (197543/1000000)⟩, ⟨138, true, (57469/200000)⟩, ⟨246, true, (179577/1000000)⟩, ⟨239, true, (85217/500000)⟩, ⟨234, true, (119049/1000000)⟩, ⟨158, true, (334133/1000000)⟩, ⟨469, true, (334613/1000000)⟩, ⟨456, true, (299741/1000000)⟩, ⟨358, true, (165343/500000)⟩, ⟨129, true, (162771/500000)⟩, ⟨49, true, (368849/1000000)⟩, ⟨38, true, (165529/500000)⟩, ⟨37, true, (161049/500000)⟩, ⟨34, true, (209551/500000)⟩, ⟨124, true, (142269/200000)⟩, ⟨237, true, (130557/1000000)⟩, ⟨579, true, (48657/500000)⟩, ⟨279, true, (76439/500000)⟩, ⟨146, false, (113567/200000)⟩, ⟨356, true, (201619/1000000)⟩, ⟨467, true, (98017/1000000)⟩, ⟨146, true, (368667/1000000)⟩, ⟨135, false, (697779/1000000)⟩, ⟨345, true, (302221/1000000)⟩, ⟨14, true, (407561/1000000)⟩, ⟨256, true, (47167/500000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 26, 29, 32, 36, 45, 46, 47, 49, 52, 54, 59, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [28, 55, 64, 60, 34], ⟨359, true, (17179/125000)⟩⟩, ⟨.polynomial 11, [65, 55, 64, 11, 38], ⟨157, true, (149731/1000000)⟩⟩, ⟨.polynomial 13, [21, 57, 16, 64, 44], ⟨149, true, (131539/1000000)⟩⟩, ⟨.polynomial 15, [71, 18, 70, 32, 17, 34, 55], ⟨169, true, (163063/1000000)⟩⟩, ⟨.polynomial 17, [67, 19, 25, 22, 3, 79, 51], ⟨379, true, (25469/200000)⟩⟩, ⟨.polynomial 18, [24, 77, 63, 84, 8, 78, 46], ⟨46, true, (126299/1000000)⟩⟩, ⟨.polynomial 19, [70, 78, 16, 82, 19, 79, 42], ⟨56, true, (38359/250000)⟩⟩, ⟨.polynomial 20, [71, 9, 5, 16, 70, 26, 52], ⟨137, true, (22967/100000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (22967/100000)⟩, ⟨56, true, (38359/250000)⟩, ⟨46, true, (126299/1000000)⟩, ⟨379, true, (25469/200000)⟩, ⟨169, true, (163063/1000000)⟩, ⟨149, true, (131539/1000000)⟩, ⟨157, true, (149731/1000000)⟩, ⟨359, true, (17179/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [2, 22, 19, 88, 23, 76, 52], ⟨69, true, (122327/1000000)⟩⟩, ⟨.polynomial 69, [19, 79, 15, 39, 22, 77, 36], ⟨268, true, (127453/1000000)⟩⟩, ⟨.polynomial 23, [74, 77, 65, 80, 9, 78, 45], ⟨256, true, (94889/1000000)⟩⟩, ⟨.polynomial 24, [40, 74, 70, 89, 86, 75, 50], ⟨17, true, (244293/1000000)⟩⟩, ⟨.polynomial 25, [87, 25, 69, 90, 16, 75, 51], ⟨78, true, (5577/31250)⟩⟩, ⟨.polynomial 27, [39, 76, 38, 77, 72, 37, 52], ⟨167, true, (189087/1000000)⟩⟩, ⟨.polynomial 29, [92, 71, 27, 89, 30, 75, 60], ⟨347, true, (31903/250000)⟩⟩, ⟨.polynomial 30, [24, 13, 34, 78, 86, 76, 53], ⟨257, true, (25297/200000)⟩⟩]
def state14 : List Endpoint := [⟨257, true, (25297/200000)⟩, ⟨347, true, (31903/250000)⟩, ⟨167, true, (189087/1000000)⟩, ⟨78, true, (5577/31250)⟩, ⟨17, true, (244293/1000000)⟩, ⟨256, true, (94889/1000000)⟩, ⟨268, true, (127453/1000000)⟩, ⟨69, true, (122327/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [25, 12, 82, 83, 87, 27, 60], ⟨369, true, (180207/1000000)⟩⟩, ⟨.polynomial 37, [93, 8, 0], ⟨39, true, (197767/500000)⟩⟩, ⟨.polynomial 38, [93, 6, 77], ⟨14, true, (430293/1000000)⟩⟩, ⟨.polynomial 40, [20, 6, 73], ⟨58, true, (44239/100000)⟩⟩, ⟨.polynomial 42, [22, 42, 76], ⟨249, true, (199039/500000)⟩⟩, ⟨.polynomial 44, [89, 88, 17], ⟨129, true, (349063/1000000)⟩⟩, ⟨.polynomial 45, [7, 85, 83], ⟨345, true, (78403/250000)⟩⟩, ⟨.polynomial 46, [8, 18, 79], ⟨349, true, (347957/1000000)⟩⟩]
def state15 : List Endpoint := [⟨349, true, (347957/1000000)⟩, ⟨345, true, (78403/250000)⟩, ⟨129, true, (349063/1000000)⟩, ⟨249, true, (199039/500000)⟩, ⟨58, true, (44239/100000)⟩, ⟨14, true, (430293/1000000)⟩, ⟨39, true, (197767/500000)⟩, ⟨369, true, (180207/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [22, 78, 77], ⟨158, true, (335731/1000000)⟩⟩, ⟨.polynomial 50, [6, 72], ⟨15, true, (70033/500000)⟩⟩, ⟨.polynomial 70, [38, 49], ⟨145, true, (33341/250000)⟩⟩, ⟨.polynomial 71, [0], ⟨134, false, (216659/250000)⟩⟩, ⟨.polynomial 52, [5], ⟨135, false, (171597/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [80, 18, 22, 108, 45, 98, 42], ⟨368, true, (157773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 20, 102, 109, 11, 49, 88], ⟨146, true, (96131/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 21, 103, 110, 106, 33, 88], ⟨467, true, (20553/200000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (20553/200000)⟩, ⟨146, true, (96131/250000)⟩, ⟨368, true, (157773/1000000)⟩, ⟨135, false, (171597/250000)⟩, ⟨134, false, (216659/250000)⟩, ⟨145, true, (33341/250000)⟩, ⟨15, true, (70033/500000)⟩, ⟨158, true, (335731/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 99, 23, 111, 110, 37, 31], ⟨356, true, (105239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 100, 24, 112, 50, 53, 28], ⟨367, true, (80109/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [81, 95, 35, 109, 50, 99, 47], ⟨378, true, (78561/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [79, 4, 103, 42, 79], ⟨246, false, (98349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [80, 5, 104, 43, 36, 96, 91], ⟨569, true, (112083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [81, 6, 105, 44, 15, 34], ⟨169, true, (84081/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [78, 0, 105, 106, 57, 17], ⟨246, true, (5637/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [79, 1, 106, 107, 48, 105, 15], ⟨346, true, (42829/200000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (42829/200000)⟩, ⟨246, true, (5637/31250)⟩, ⟨169, true, (84081/500000)⟩, ⟨569, true, (112083/1000000)⟩, ⟨246, false, (98349/250000)⟩, ⟨378, true, (78561/500000)⟩, ⟨367, true, (80109/500000)⟩, ⟨356, true, (105239/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨346, true, (42829/200000)⟩, ⟨246, true, (5637/31250)⟩, ⟨169, true, (84081/500000)⟩, ⟨569, true, (112083/1000000)⟩, ⟨246, false, (98349/250000)⟩, ⟨378, true, (78561/500000)⟩, ⟨367, true, (80109/500000)⟩, ⟨356, true, (105239/500000)⟩, ⟨467, true, (20553/200000)⟩, ⟨368, true, (157773/1000000)⟩, ⟨135, false, (171597/250000)⟩, ⟨134, false, (216659/250000)⟩, ⟨15, true, (70033/500000)⟩, ⟨158, true, (335731/1000000)⟩, ⟨345, true, (78403/250000)⟩, ⟨129, true, (349063/1000000)⟩, ⟨249, true, (199039/500000)⟩, ⟨58, true, (44239/100000)⟩, ⟨14, true, (430293/1000000)⟩, ⟨39, true, (197767/500000)⟩, ⟨369, true, (180207/1000000)⟩, ⟨257, true, (25297/200000)⟩, ⟨347, true, (31903/250000)⟩, ⟨167, true, (189087/1000000)⟩, ⟨78, true, (5577/31250)⟩, ⟨256, true, (94889/1000000)⟩, ⟨137, true, (22967/100000)⟩, ⟨56, true, (38359/250000)⟩, ⟨46, true, (126299/1000000)⟩, ⟨149, true, (131539/1000000)⟩, ⟨359, true, (17179/125000)⟩, ⟨259, true, (136223/1000000)⟩, ⟨248, true, (114337/1000000)⟩, ⟨239, true, (85217/500000)⟩, ⟨234, true, (119049/1000000)⟩, ⟨469, true, (334613/1000000)⟩, ⟨49, true, (368849/1000000)⟩, ⟨124, true, (142269/200000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 34, 37, 39, 40, 43, 48, 49, 51, 55, 59, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [45, 2, 69, 70, 49, 29], ⟨146, false, (283161/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [45, 65, 66, 23, 20, 37, 77], ⟨79, true, (39053/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 66, 67, 24, 74, 3, 27], ⟨267, true, (27227/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [47, 67, 68, 25, 36, 19, 34], ⟨279, true, (188571/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [48, 68, 69, 26, 24, 39, 7], ⟨679, true, (81737/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 67, 31, 27, 35, 68, 63], ⟨579, true, (12221/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [49, 63, 11, 71, 86, 23], ⟨57, true, (174789/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [50, 64, 12, 72, 73, 20], ⟨157, true, (150027/1000000)⟩⟩]
def state18 : List Endpoint := [⟨157, true, (150027/1000000)⟩, ⟨57, true, (174789/1000000)⟩, ⟨579, true, (12221/125000)⟩, ⟨679, true, (81737/500000)⟩, ⟨279, true, (188571/1000000)⟩, ⟨267, true, (27227/250000)⟩, ⟨79, true, (39053/200000)⟩, ⟨146, false, (283161/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 31, 16, 70, 42, 81, 80], ⟨237, true, (135449/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 32, 17, 71, 46, 10], ⟨247, true, (158703/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 33, 18, 72, 58, 25, 79], ⟨279, false, (23943/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [49, 67, 68, 3, 38, 86, 85], ⟨67, true, (100207/1000000)⟩⟩, ⟨.polynomial 53, [9, 20], ⟨124, true, (718523/1000000)⟩⟩, ⟨.polynomial 54, [91, 41, 13], ⟨34, true, (108361/250000)⟩⟩, ⟨.polynomial 55, [92, 2, 20], ⟨37, true, (14137/40000)⟩⟩, ⟨.polynomial 56, [93, 89, 24], ⟨38, true, (343773/1000000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (343773/1000000)⟩, ⟨37, true, (14137/40000)⟩, ⟨34, true, (108361/250000)⟩, ⟨124, true, (718523/1000000)⟩, ⟨67, true, (100207/1000000)⟩, ⟨279, false, (23943/50000)⟩, ⟨247, true, (158703/1000000)⟩, ⟨237, true, (135449/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [93, 14, 75], ⟨49, true, (76253/200000)⟩⟩, ⟨.polynomial 58, [10, 41, 74], ⟨58, true, (446253/1000000)⟩⟩, ⟨.polynomial 59, [8, 39, 82], ⟨245, true, (94547/250000)⟩⟩, ⟨.polynomial 60, [9, 15, 78], ⟨249, true, (220137/500000)⟩⟩, ⟨.polynomial 72, [90, 17, 43], ⟨127, true, (78199/200000)⟩⟩, ⟨.polynomial 62, [91, 90, 23], ⟨129, true, (177081/500000)⟩⟩, ⟨.polynomial 63, [87, 27, 79], ⟨358, true, (171561/500000)⟩⟩, ⟨.polynomial 73, [85, 31, 46], ⟨146, true, (96213/250000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (96213/250000)⟩, ⟨358, true, (171561/500000)⟩, ⟨129, true, (177081/500000)⟩, ⟨127, true, (78199/200000)⟩, ⟨249, true, (220137/500000)⟩, ⟨245, true, (94547/250000)⟩, ⟨58, true, (446253/1000000)⟩, ⟨49, true, (76253/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [32, 83, 19], ⟨469, true, (359239/1000000)⟩⟩, ⟨.polynomial 66, [17, 82, 81], ⟨158, true, (336027/1000000)⟩⟩, ⟨.polynomial 0, [99, 58, 97, 13, 72], ⟨234, true, (24273/200000)⟩⟩, ⟨.polynomial 1, [0, 5, 100, 7, 76], ⟨239, true, (38079/200000)⟩⟩, ⟨.polynomial 2, [15, 97, 8, 98, 73], ⟨246, true, (47103/250000)⟩⟩, ⟨.polynomial 4, [108, 6, 13, 95, 81], ⟨138, true, (37287/125000)⟩⟩, ⟨.polynomial 5, [103, 7, 101, 96, 72], ⟨235, true, (202571/1000000)⟩⟩, ⟨.polynomial 67, [17, 92, 49, 98, 42], ⟨48, true, (37143/200000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (37143/200000)⟩, ⟨235, true, (202571/1000000)⟩, ⟨138, true, (37287/125000)⟩, ⟨246, true, (47103/250000)⟩, ⟨239, true, (38079/200000)⟩, ⟨234, true, (24273/200000)⟩, ⟨158, true, (336027/1000000)⟩, ⟨469, true, (359239/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨48, true, (37143/200000)⟩, ⟨235, true, (202571/1000000)⟩, ⟨138, true, (37287/125000)⟩, ⟨246, true, (47103/250000)⟩, ⟨239, true, (38079/200000)⟩, ⟨234, true, (24273/200000)⟩, ⟨158, true, (336027/1000000)⟩, ⟨469, true, (359239/1000000)⟩, ⟨146, true, (96213/250000)⟩, ⟨358, true, (171561/500000)⟩, ⟨129, true, (177081/500000)⟩, ⟨127, true, (78199/200000)⟩, ⟨249, true, (220137/500000)⟩, ⟨245, true, (94547/250000)⟩, ⟨58, true, (446253/1000000)⟩, ⟨49, true, (76253/200000)⟩, ⟨38, true, (343773/1000000)⟩, ⟨37, true, (14137/40000)⟩, ⟨34, true, (108361/250000)⟩, ⟨124, true, (718523/1000000)⟩, ⟨279, false, (23943/50000)⟩, ⟨237, true, (135449/1000000)⟩, ⟨579, true, (12221/125000)⟩, ⟨279, true, (188571/1000000)⟩, ⟨267, true, (27227/250000)⟩, ⟨146, false, (283161/500000)⟩, ⟨246, false, (98349/250000)⟩, ⟨356, true, (105239/500000)⟩, ⟨467, true, (20553/200000)⟩, ⟨135, false, (171597/250000)⟩, ⟨134, false, (216659/250000)⟩, ⟨15, true, (70033/500000)⟩, ⟨345, true, (78403/250000)⟩, ⟨14, true, (430293/1000000)⟩, ⟨257, true, (25297/200000)⟩, ⟨256, true, (94889/1000000)⟩, ⟨149, true, (131539/1000000)⟩, ⟨359, true, (17179/125000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 26, 28, 29, 31, 36, 39, 40, 42, 43, 44, 46, 50, 53, 57, 61, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 7, [5, 61, 19, 67, 30], ⟨248, true, (116177/1000000)⟩⟩, ⟨.polynomial 74, [14, 37, 20, 64, 49], ⟨145, true, (6841/50000)⟩⟩, ⟨.polynomial 68, [21, 30, 5, 64, 27], ⟨247, true, (40331/250000)⟩⟩, ⟨.polynomial 75, [82, 61, 34, 40, 32], ⟨59, true, (47929/500000)⟩⟩, ⟨.polynomial 8, [83, 61, 18, 69, 47], ⟨57, true, (35101/200000)⟩⟩, ⟨.polynomial 10, [37, 63, 71, 68, 45], ⟨359, true, (2789/20000)⟩⟩, ⟨.polynomial 11, [72, 63, 71, 12, 49], ⟨157, true, (75041/500000)⟩⟩, ⟨.polynomial 13, [26, 65, 17, 5, 54], ⟨149, true, (139591/1000000)⟩⟩]
def state22 : List Endpoint := [⟨149, true, (139591/1000000)⟩, ⟨157, true, (75041/500000)⟩, ⟨359, true, (2789/20000)⟩, ⟨57, true, (35101/200000)⟩, ⟨59, true, (47929/500000)⟩, ⟨247, true, (40331/250000)⟩, ⟨145, true, (6841/50000)⟩, ⟨248, true, (116177/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 76, [78, 15, 77, 16, 34], ⟨169, true, (35181/200000)⟩⟩, ⟨.polynomial 77, [21, 67, 19, 72, 48], ⟨259, true, (147791/1000000)⟩⟩, ⟨.polynomial 17, [75, 25, 32, 28, 4, 86, 61], ⟨379, true, (131599/1000000)⟩⟩, ⟨.polynomial 18, [30, 85, 72, 91, 10, 86, 57], ⟨46, true, (12733/100000)⟩⟩, ⟨.polynomial 19, [78, 86, 18, 89, 21, 87, 54], ⟨56, true, (19421/125000)⟩⟩, ⟨.polynomial 22, [1, 23, 20, 94, 28, 83, 62], ⟨69, true, (32713/250000)⟩⟩, ⟨.polynomial 69, [20, 86, 16, 49, 23, 84, 43], ⟨268, true, (16657/125000)⟩⟩, ⟨.polynomial 23, [81, 84, 73, 87, 9, 85, 56], ⟨256, true, (95161/1000000)⟩⟩]
def state23 : List Endpoint := [⟨256, true, (95161/1000000)⟩, ⟨268, true, (16657/125000)⟩, ⟨69, true, (32713/250000)⟩, ⟨56, true, (19421/125000)⟩, ⟨46, true, (12733/100000)⟩, ⟨379, true, (131599/1000000)⟩, ⟨259, true, (147791/1000000)⟩, ⟨169, true, (35181/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [74, 13, 8, 50, 79, 27, 36], ⟨145, true, (144137/1000000)⟩⟩, ⟨.polynomial 24, [50, 82, 79, 96, 93, 83, 61], ⟨17, true, (31039/125000)⟩⟩, ⟨.polynomial 25, [94, 27, 78, 97, 18, 83, 62], ⟨78, true, (91/500)⟩⟩, ⟨.polynomial 27, [27, 84, 47, 85, 81, 46, 63], ⟨167, true, (19779/100000)⟩⟩, ⟨.polynomial 29, [99, 80, 29, 96, 36, 84, 70], ⟨347, true, (65187/500000)⟩⟩, ⟨.polynomial 30, [26, 14, 40, 86, 94, 85, 51], ⟨257, true, (128063/1000000)⟩⟩, ⟨.polynomial 32, [27, 13, 90, 91, 95, 29, 71], ⟨369, true, (190319/1000000)⟩⟩, ⟨.polynomial 37, [100, 9, 0], ⟨39, true, (414171/1000000)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (414171/1000000)⟩, ⟨369, true, (190319/1000000)⟩, ⟨257, true, (128063/1000000)⟩, ⟨347, true, (65187/500000)⟩, ⟨167, true, (19779/100000)⟩, ⟨78, true, (91/500)⟩, ⟨17, true, (31039/125000)⟩, ⟨145, true, (144137/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 38, [100, 6, 86], ⟨14, true, (54289/125000)⟩⟩, ⟨.polynomial 40, [20, 6, 82], ⟨58, true, (90101/200000)⟩⟩, ⟨.polynomial 42, [23, 49, 85], ⟨249, true, (88579/200000)⟩⟩, ⟨.polynomial 43, [97, 51, 7], ⟨127, true, (199849/500000)⟩⟩, ⟨.polynomial 44, [98, 97, 19], ⟨129, true, (72381/200000)⟩⟩, ⟨.polynomial 45, [8, 94, 93], ⟨345, true, (158187/500000)⟩⟩, ⟨.polynomial 46, [9, 19, 89], ⟨349, true, (354973/1000000)⟩⟩, ⟨.polynomial 79, [93, 59, 11], ⟨146, true, (78711/200000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (78711/200000)⟩, ⟨349, true, (354973/1000000)⟩, ⟨345, true, (158187/500000)⟩, ⟨129, true, (72381/200000)⟩, ⟨127, true, (199849/500000)⟩, ⟨249, true, (88579/200000)⟩, ⟨58, true, (90101/200000)⟩, ⟨14, true, (54289/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [25, 89, 88], ⟨158, true, (168041/500000)⟩⟩, ⟨.polynomial 50, [8, 84], ⟨15, true, (70687/500000)⟩⟩, ⟨.polynomial 71, [17], ⟨134, false, (855863/1000000)⟩⟩, ⟨.polynomial 52, [5], ⟨135, false, (341813/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 39, 24, 116, 52, 107, 103], ⟨368, true, (40369/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 22, 111, 117, 113, 34, 97], ⟨467, true, (10427/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [91, 107, 24, 118, 117, 39, 32], ⟨356, true, (53443/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [92, 108, 25, 119, 56, 60, 28], ⟨367, true, (84571/500000)⟩⟩]
def state26 : List Endpoint := [⟨367, true, (84571/500000)⟩, ⟨356, true, (53443/250000)⟩, ⟨467, true, (10427/100000)⟩, ⟨368, true, (40369/250000)⟩, ⟨135, false, (341813/500000)⟩, ⟨134, false, (855863/1000000)⟩, ⟨15, true, (70687/500000)⟩, ⟨158, true, (168041/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨367, true, (84571/500000)⟩, ⟨356, true, (53443/250000)⟩, ⟨467, true, (10427/100000)⟩, ⟨368, true, (40369/250000)⟩, ⟨135, false, (341813/500000)⟩, ⟨134, false, (855863/1000000)⟩, ⟨15, true, (70687/500000)⟩, ⟨158, true, (168041/500000)⟩, ⟨146, true, (78711/200000)⟩, ⟨349, true, (354973/1000000)⟩, ⟨345, true, (158187/500000)⟩, ⟨129, true, (72381/200000)⟩, ⟨127, true, (199849/500000)⟩, ⟨249, true, (88579/200000)⟩, ⟨58, true, (90101/200000)⟩, ⟨14, true, (54289/125000)⟩, ⟨39, true, (414171/1000000)⟩, ⟨369, true, (190319/1000000)⟩, ⟨257, true, (128063/1000000)⟩, ⟨347, true, (65187/500000)⟩, ⟨167, true, (19779/100000)⟩, ⟨78, true, (91/500)⟩, ⟨145, true, (144137/1000000)⟩, ⟨256, true, (95161/1000000)⟩, ⟨56, true, (19421/125000)⟩, ⟨46, true, (12733/100000)⟩, ⟨259, true, (147791/1000000)⟩, ⟨149, true, (139591/1000000)⟩, ⟨359, true, (2789/20000)⟩, ⟨57, true, (35101/200000)⟩, ⟨59, true, (47929/500000)⟩, ⟨247, true, (40331/250000)⟩, ⟨248, true, (116177/1000000)⟩, ⟨246, true, (47103/250000)⟩, ⟨239, true, (38079/200000)⟩, ⟨234, true, (24273/200000)⟩, ⟨469, true, (359239/1000000)⟩, ⟨358, true, (171561/500000)⟩, ⟨49, true, (76253/200000)⟩, ⟨38, true, (343773/1000000)⟩, ⟨124, true, (718523/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 30, 32, 34, 35, 36, 37, 39, 43, 44, 45, 47, 49, 55, 56, 59, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [54, 67, 29, 79, 39, 70, 37], ⟨378, true, (160511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [53, 9, 74, 34, 53], ⟨246, false, (76873/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [54, 10, 75, 35, 28, 68, 63], ⟨569, true, (117759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [55, 11, 76, 36, 14, 30], ⟨169, true, (35689/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 69, 16, 35, 30, 70, 65], ⟨579, true, (1977/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [53, 1, 77, 78, 45, 18], ⟨246, true, (94419/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 2, 78, 79, 41, 77, 15], ⟨346, true, (216849/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [55, 3, 79, 80, 59, 34], ⟨146, false, (141253/250000)⟩⟩]
def state27 : List Endpoint := [⟨146, false, (141253/250000)⟩, ⟨346, true, (216849/1000000)⟩, ⟨246, true, (94419/500000)⟩, ⟨579, true, (1977/20000)⟩, ⟨169, true, (35689/200000)⟩, ⟨569, true, (117759/1000000)⟩, ⟨246, false, (76873/200000)⟩, ⟨378, true, (160511/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [55, 75, 76, 27, 24, 46, 38], ⟨79, true, (202603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [56, 76, 77, 28, 84, 3, 32], ⟨267, true, (110481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [57, 77, 78, 29, 44, 23, 36], ⟨279, true, (103751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [58, 78, 79, 30, 28, 47, 8], ⟨679, true, (34657/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [58, 72, 11, 80, 94, 26], ⟨57, true, (176293/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [59, 73, 12, 81, 82, 20], ⟨157, true, (150093/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 34, 16, 79, 49, 90, 89], ⟨237, true, (68627/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 35, 17, 80, 55, 9], ⟨247, true, (81841/500000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (81841/500000)⟩, ⟨237, true, (68627/500000)⟩, ⟨157, true, (150093/1000000)⟩, ⟨57, true, (176293/1000000)⟩, ⟨679, true, (34657/200000)⟩, ⟨279, true, (103751/500000)⟩, ⟨267, true, (110481/1000000)⟩, ⟨79, true, (202603/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [8, 36, 18, 81, 67, 27, 88], ⟨279, false, (236213/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 76, 77, 3, 41, 95, 94], ⟨67, true, (50219/500000)⟩⟩, ⟨.polynomial 53, [8, 20], ⟨124, true, (721601/1000000)⟩⟩, ⟨.polynomial 54, [99, 44, 12], ⟨34, true, (437179/1000000)⟩⟩, ⟨.polynomial 55, [100, 2, 20], ⟨37, true, (18129/50000)⟩⟩, ⟨.polynomial 56, [101, 98, 24], ⟨38, true, (86869/250000)⟩⟩, ⟨.polynomial 57, [101, 13, 84], ⟨49, true, (388603/1000000)⟩⟩, ⟨.polynomial 58, [10, 44, 83], ⟨58, true, (451293/1000000)⟩⟩]
def state29 : List Endpoint := [⟨58, true, (451293/1000000)⟩, ⟨49, true, (388603/1000000)⟩, ⟨38, true, (86869/250000)⟩, ⟨37, true, (18129/50000)⟩, ⟨34, true, (437179/1000000)⟩, ⟨124, true, (721601/1000000)⟩, ⟨67, true, (50219/500000)⟩, ⟨279, false, (236213/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨58, true, (451293/1000000)⟩, ⟨49, true, (388603/1000000)⟩, ⟨38, true, (86869/250000)⟩, ⟨37, true, (18129/50000)⟩, ⟨34, true, (437179/1000000)⟩, ⟨124, true, (721601/1000000)⟩, ⟨279, false, (236213/500000)⟩, ⟨247, true, (81841/500000)⟩, ⟨237, true, (68627/500000)⟩, ⟨157, true, (150093/1000000)⟩, ⟨679, true, (34657/200000)⟩, ⟨279, true, (103751/500000)⟩, ⟨267, true, (110481/1000000)⟩, ⟨146, false, (141253/250000)⟩, ⟨579, true, (1977/20000)⟩, ⟨169, true, (35689/200000)⟩, ⟨246, false, (76873/200000)⟩, ⟨378, true, (160511/1000000)⟩, ⟨356, true, (53443/250000)⟩, ⟨467, true, (10427/100000)⟩, ⟨135, false, (341813/500000)⟩, ⟨134, false, (855863/1000000)⟩, ⟨15, true, (70687/500000)⟩, ⟨345, true, (158187/500000)⟩, ⟨14, true, (54289/125000)⟩, ⟨257, true, (128063/1000000)⟩, ⟨167, true, (19779/100000)⟩, ⟨145, true, (144137/1000000)⟩, ⟨256, true, (95161/1000000)⟩, ⟨359, true, (2789/20000)⟩, ⟨248, true, (116177/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 19, 20, 22, 23, 25, 26, 28, 29, 30, 34, 39, 42, 44, 46, 47, 52, 56, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 60, [7, 11, 52], ⟨249, true, (58023/125000)⟩⟩, ⟨.polynomial 72, [64, 13, 27], ⟨127, true, (401271/1000000)⟩⟩, ⟨.polynomial 62, [65, 64, 17], ⟨129, true, (72889/200000)⟩⟩, ⟨.polynomial 63, [61, 20, 53], ⟨358, true, (346511/1000000)⟩⟩, ⟨.polynomial 73, [59, 23, 30], ⟨146, true, (19753/50000)⟩⟩, ⟨.polynomial 65, [24, 57, 15], ⟨469, true, (74111/200000)⟩⟩, ⟨.polynomial 66, [15, 56, 55], ⟨158, true, (336093/1000000)⟩⟩, ⟨.polynomial 0, [73, 37, 71, 12, 46], ⟨234, true, (30587/250000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (30587/250000)⟩, ⟨158, true, (336093/1000000)⟩, ⟨469, true, (74111/200000)⟩, ⟨146, true, (19753/50000)⟩, ⟨358, true, (346511/1000000)⟩, ⟨129, true, (72889/200000)⟩, ⟨127, true, (401271/1000000)⟩, ⟨249, true, (58023/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 1, [0, 5, 74, 7, 50], ⟨239, true, (199899/1000000)⟩⟩, ⟨.polynomial 2, [14, 71, 8, 72, 47], ⟨246, true, (241/1250)⟩⟩, ⟨.polynomial 4, [81, 6, 12, 69, 55], ⟨138, true, (30141/100000)⟩⟩, ⟨.polynomial 5, [77, 7, 75, 70, 46], ⟨235, true, (203941/1000000)⟩⟩, ⟨.polynomial 67, [16, 66, 36, 72, 33], ⟨48, true, (189707/1000000)⟩⟩, ⟨.polynomial 7, [5, 67, 18, 73, 34], ⟨248, true, (59147/500000)⟩⟩, ⟨.polynomial 68, [19, 33, 4, 69, 27], ⟨247, true, (82451/500000)⟩⟩, ⟨.polynomial 75, [87, 66, 37, 44, 35], ⟨59, true, (3877/40000)⟩⟩]
def state31 : List Endpoint := [⟨59, true, (3877/40000)⟩, ⟨247, true, (82451/500000)⟩, ⟨248, true, (59147/500000)⟩, ⟨48, true, (189707/1000000)⟩, ⟨235, true, (203941/1000000)⟩, ⟨138, true, (30141/100000)⟩, ⟨246, true, (241/1250)⟩, ⟨239, true, (199899/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 8, [88, 66, 16, 74, 52], ⟨57, true, (176439/1000000)⟩⟩, ⟨.polynomial 10, [40, 68, 76, 73, 50], ⟨359, true, (139939/1000000)⟩⟩, ⟨.polynomial 11, [77, 68, 76, 11, 54], ⟨157, true, (30019/200000)⟩⟩, ⟨.polynomial 13, [24, 70, 16, 46, 59], ⟨149, true, (14487/100000)⟩⟩, ⟨.polynomial 76, [83, 14, 82, 15, 36], ⟨169, true, (92623/500000)⟩⟩, ⟨.polynomial 77, [20, 72, 18, 77, 53], ⟨259, true, (19269/125000)⟩⟩, ⟨.polynomial 17, [80, 23, 36, 26, 4, 91, 66], ⟨379, true, (33467/250000)⟩⟩, ⟨.polynomial 18, [28, 90, 77, 96, 9, 91, 62], ⟨46, true, (31981/250000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (31981/250000)⟩, ⟨379, true, (33467/250000)⟩, ⟨259, true, (19269/125000)⟩, ⟨169, true, (92623/500000)⟩, ⟨149, true, (14487/100000)⟩, ⟨157, true, (30019/200000)⟩, ⟨359, true, (139939/1000000)⟩, ⟨57, true, (176439/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 19, [83, 91, 17, 94, 20, 92, 59], ⟨56, true, (77917/500000)⟩⟩, ⟨.polynomial 22, [1, 22, 19, 99, 26, 88, 67], ⟨69, true, (33649/250000)⟩⟩, ⟨.polynomial 69, [19, 91, 15, 54, 22, 89, 46], ⟨268, true, (134817/1000000)⟩⟩, ⟨.polynomial 23, [86, 89, 78, 92, 9, 90, 61], ⟨256, true, (95227/1000000)⟩⟩, ⟨.polynomial 78, [79, 13, 8, 53, 84, 26, 34], ⟨145, true, (6029/40000)⟩⟩, ⟨.polynomial 24, [53, 87, 84, 101, 98, 88, 66], ⟨17, true, (124511/500000)⟩⟩, ⟨.polynomial 25, [99, 26, 83, 102, 17, 88, 67], ⟨78, true, (36661/200000)⟩⟩, ⟨.polynomial 27, [26, 89, 50, 90, 86, 49, 68], ⟨167, true, (201533/1000000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (201533/1000000)⟩, ⟨78, true, (36661/200000)⟩, ⟨17, true, (124511/500000)⟩, ⟨145, true, (6029/40000)⟩, ⟨256, true, (95227/1000000)⟩, ⟨268, true, (134817/1000000)⟩, ⟨69, true, (33649/250000)⟩, ⟨56, true, (77917/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 29, [104, 85, 28, 101, 34, 89, 75], ⟨347, true, (8197/62500)⟩⟩, ⟨.polynomial 30, [25, 14, 38, 91, 99, 90, 54], ⟨257, true, (16273/125000)⟩⟩, ⟨.polynomial 32, [26, 13, 95, 96, 100, 28, 76], ⟨369, true, (39091/200000)⟩⟩, ⟨.polynomial 37, [105, 9, 0], ⟨39, true, (423051/1000000)⟩⟩, ⟨.polynomial 38, [105, 6, 91], ⟨14, true, (217511/500000)⟩⟩, ⟨.polynomial 40, [20, 6, 87], ⟨58, true, (56593/125000)⟩⟩, ⟨.polynomial 42, [23, 49, 90], ⟨249, true, (116351/250000)⟩⟩, ⟨.polynomial 43, [102, 51, 7], ⟨127, true, (202507/500000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (202507/500000)⟩, ⟨249, true, (116351/250000)⟩, ⟨58, true, (56593/125000)⟩, ⟨14, true, (217511/500000)⟩, ⟨39, true, (423051/1000000)⟩, ⟨369, true, (39091/200000)⟩, ⟨257, true, (16273/125000)⟩, ⟨347, true, (8197/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨127, true, (202507/500000)⟩, ⟨249, true, (116351/250000)⟩, ⟨58, true, (56593/125000)⟩, ⟨14, true, (217511/500000)⟩, ⟨39, true, (423051/1000000)⟩, ⟨369, true, (39091/200000)⟩, ⟨257, true, (16273/125000)⟩, ⟨347, true, (8197/62500)⟩, ⟨167, true, (201533/1000000)⟩, ⟨78, true, (36661/200000)⟩, ⟨145, true, (6029/40000)⟩, ⟨256, true, (95227/1000000)⟩, ⟨268, true, (134817/1000000)⟩, ⟨69, true, (33649/250000)⟩, ⟨56, true, (77917/500000)⟩, ⟨46, true, (31981/250000)⟩, ⟨379, true, (33467/250000)⟩, ⟨259, true, (19269/125000)⟩, ⟨169, true, (92623/500000)⟩, ⟨149, true, (14487/100000)⟩, ⟨157, true, (30019/200000)⟩, ⟨359, true, (139939/1000000)⟩, ⟨57, true, (176439/1000000)⟩, ⟨59, true, (3877/40000)⟩, ⟨247, true, (82451/500000)⟩, ⟨248, true, (59147/500000)⟩, ⟨235, true, (203941/1000000)⟩, ⟨246, true, (241/1250)⟩, ⟨239, true, (199899/1000000)⟩, ⟨234, true, (30587/250000)⟩, ⟨469, true, (74111/200000)⟩, ⟨358, true, (346511/1000000)⟩, ⟨49, true, (388603/1000000)⟩, ⟨38, true, (86869/250000)⟩, ⟨37, true, (18129/50000)⟩, ⟨124, true, (721601/1000000)⟩, ⟨237, true, (68627/500000)⟩, ⟨467, true, (10427/100000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 34, 36, 41, 42, 43, 45, 48, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [70, 69, 18], ⟨129, true, (185623/500000)⟩⟩, ⟨.polynomial 45, [8, 66, 65], ⟨345, true, (9911/31250)⟩⟩, ⟨.polynomial 46, [9, 18, 61], ⟨349, true, (17901/50000)⟩⟩, ⟨.polynomial 79, [65, 40, 11], ⟨146, true, (398803/1000000)⟩⟩, ⟨.polynomial 49, [24, 61, 60], ⟨158, true, (67219/200000)⟩⟩, ⟨.polynomial 50, [8, 56], ⟨15, true, (28321/200000)⟩⟩, ⟨.polynomial 71, [16], ⟨134, false, (33971/40000)⟩⟩, ⟨.polynomial 52, [5], ⟨135, false, (21339/31250)⟩⟩]
def state35 : List Endpoint := [⟨135, false, (21339/31250)⟩, ⟨134, false, (33971/40000)⟩, ⟨15, true, (28321/200000)⟩, ⟨158, true, (67219/200000)⟩, ⟨146, true, (398803/1000000)⟩, ⟨349, true, (17901/50000)⟩, ⟨345, true, (9911/31250)⟩, ⟨129, true, (185623/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 35, 23, 88, 41, 79, 75], ⟨368, true, (32821/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 21, 83, 89, 85, 33, 69], ⟨467, true, (104861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 79, 23, 90, 44, 46, 26], ⟨367, true, (172463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [62, 75, 33, 87, 44, 78, 42], ⟨378, true, (161467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [61, 8, 82, 39, 61], ⟨246, false, (379117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 9, 83, 40, 30, 76, 71], ⟨569, true, (60501/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [63, 10, 84, 41, 13, 33], ⟨169, true, (185467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [64, 77, 15, 39, 32, 78, 73], ⟨579, true, (9953/100000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (9953/100000)⟩, ⟨169, true, (185467/1000000)⟩, ⟨569, true, (60501/500000)⟩, ⟨246, false, (379117/1000000)⟩, ⟨378, true, (161467/1000000)⟩, ⟨367, true, (172463/1000000)⟩, ⟨467, true, (104861/1000000)⟩, ⟨368, true, (32821/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 1, 85, 86, 51, 17], ⟨246, true, (96499/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 2, 86, 87, 46, 85, 14], ⟨346, true, (218007/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [63, 3, 87, 88, 44, 84, 39], ⟨356, true, (10747/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 4, 88, 89, 68, 38], ⟨146, false, (282077/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [64, 84, 85, 27, 24, 52, 43], ⟨79, true, (206161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [65, 85, 86, 28, 93, 4, 32], ⟨267, true, (27809/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [66, 86, 87, 29, 50, 23, 39], ⟨279, true, (108637/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [67, 87, 88, 30, 28, 53, 9], ⟨679, true, (17829/100000)⟩⟩]
def state37 : List Endpoint := [⟨679, true, (17829/100000)⟩, ⟨279, true, (108637/500000)⟩, ⟨267, true, (27809/250000)⟩, ⟨79, true, (206161/1000000)⟩, ⟨146, false, (282077/500000)⟩, ⟨356, true, (10747/50000)⟩, ⟨346, true, (218007/1000000)⟩, ⟨246, true, (96499/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [67, 81, 12, 89, 103, 26], ⟨57, true, (44177/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 33, 15, 87, 54, 98, 97], ⟨237, true, (17257/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 34, 16, 88, 61, 9], ⟨247, true, (165941/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 35, 17, 89, 75, 26, 96], ⟨279, false, (468841/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [66, 84, 85, 48, 42, 103, 102], ⟨67, true, (100493/1000000)⟩⟩, ⟨.polynomial 53, [7, 19], ⟨124, true, (722947/1000000)⟩⟩, ⟨.polynomial 54, [107, 45, 12], ⟨34, true, (438931/1000000)⟩⟩, ⟨.polynomial 55, [108, 2, 20], ⟨37, true, (91489/250000)⟩⟩]
def state38 : List Endpoint := [⟨37, true, (91489/250000)⟩, ⟨34, true, (438931/1000000)⟩, ⟨124, true, (722947/1000000)⟩, ⟨67, true, (100493/1000000)⟩, ⟨279, false, (468841/1000000)⟩, ⟨247, true, (165941/1000000)⟩, ⟨237, true, (17257/125000)⟩, ⟨57, true, (44177/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨37, true, (91489/250000)⟩, ⟨34, true, (438931/1000000)⟩, ⟨124, true, (722947/1000000)⟩, ⟨279, false, (468841/1000000)⟩, ⟨247, true, (165941/1000000)⟩, ⟨237, true, (17257/125000)⟩, ⟨57, true, (44177/250000)⟩, ⟨679, true, (17829/100000)⟩, ⟨279, true, (108637/500000)⟩, ⟨267, true, (27809/250000)⟩, ⟨79, true, (206161/1000000)⟩, ⟨146, false, (282077/500000)⟩, ⟨356, true, (10747/50000)⟩, ⟨579, true, (9953/100000)⟩, ⟨169, true, (185467/1000000)⟩, ⟨246, false, (379117/1000000)⟩, ⟨378, true, (161467/1000000)⟩, ⟨467, true, (104861/1000000)⟩, ⟨368, true, (32821/200000)⟩, ⟨135, false, (21339/31250)⟩, ⟨134, false, (33971/40000)⟩, ⟨15, true, (28321/200000)⟩, ⟨158, true, (67219/200000)⟩, ⟨345, true, (9911/31250)⟩, ⟨14, true, (217511/500000)⟩, ⟨257, true, (16273/125000)⟩, ⟨167, true, (201533/1000000)⟩, ⟨78, true, (36661/200000)⟩, ⟨145, true, (6029/40000)⟩, ⟨256, true, (95227/1000000)⟩, ⟨157, true, (30019/200000)⟩, ⟨359, true, (139939/1000000)⟩, ⟨248, true, (59147/500000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 30, 35, 38, 40, 41, 42, 43, 52, 53, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 56, [72, 69, 18], ⟨38, true, (70021/200000)⟩⟩, ⟨.polynomial 57, [72, 11, 55], ⟨49, true, (392161/1000000)⟩⟩, ⟨.polynomial 58, [8, 29, 54], ⟨58, true, (453013/1000000)⟩⟩, ⟨.polynomial 60, [7, 11, 57], ⟨249, true, (95243/200000)⟩⟩, ⟨.polynomial 72, [69, 13, 30], ⟨127, true, (405769/1000000)⟩⟩, ⟨.polynomial 62, [70, 69, 19], ⟨129, true, (371467/1000000)⟩⟩, ⟨.polynomial 63, [66, 22, 58], ⟨358, true, (347467/1000000)⟩⟩, ⟨.polynomial 73, [64, 24, 33], ⟨146, true, (199697/500000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (199697/500000)⟩, ⟨358, true, (347467/1000000)⟩, ⟨129, true, (371467/1000000)⟩, ⟨127, true, (405769/1000000)⟩, ⟨249, true, (95243/200000)⟩, ⟨58, true, (453013/1000000)⟩, ⟨49, true, (392161/1000000)⟩, ⟨38, true, (70021/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 65, [25, 62, 15], ⟨469, true, (376151/1000000)⟩⟩, ⟨.polynomial 0, [77, 41, 75, 11, 50], ⟨234, true, (30807/250000)⟩⟩, ⟨.polynomial 1, [0, 4, 78, 6, 54], ⟨239, true, (41023/200000)⟩⟩, ⟨.polynomial 2, [13, 75, 7, 76, 51], ⟨246, true, (7799/40000)⟩⟩, ⟨.polynomial 4, [85, 5, 11, 73, 59], ⟨138, true, (151577/500000)⟩⟩, ⟨.polynomial 5, [81, 6, 79, 74, 50], ⟨235, true, (25541/125000)⟩⟩, ⟨.polynomial 67, [15, 70, 38, 76, 34], ⟨48, true, (23979/125000)⟩⟩, ⟨.polynomial 7, [5, 71, 17, 77, 35], ⟨248, true, (3739/31250)⟩⟩]
def state40 : List Endpoint := [⟨248, true, (3739/31250)⟩, ⟨48, true, (23979/125000)⟩, ⟨235, true, (25541/125000)⟩, ⟨138, true, (151577/500000)⟩, ⟨246, true, (7799/40000)⟩, ⟨239, true, (41023/200000)⟩, ⟨234, true, (30807/250000)⟩, ⟨469, true, (376151/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [18, 33, 4, 73, 27], ⟨247, true, (166517/1000000)⟩⟩, ⟨.polynomial 75, [91, 70, 38, 48, 36], ⟨59, true, (3037/31250)⟩⟩, ⟨.polynomial 8, [92, 70, 15, 78, 56], ⟨57, true, (88379/500000)⟩⟩, ⟨.polynomial 10, [42, 72, 80, 77, 54], ⟨359, true, (140077/1000000)⟩⟩, ⟨.polynomial 13, [22, 73, 14, 48, 62], ⟨149, true, (149211/1000000)⟩⟩, ⟨.polynomial 76, [86, 12, 85, 13, 36], ⟨169, true, (95123/500000)⟩⟩, ⟨.polynomial 77, [18, 75, 16, 80, 56], ⟨259, true, (2464/15625)⟩⟩, ⟨.polynomial 17, [83, 21, 36, 24, 3, 94, 69], ⟨379, true, (2701/20000)⟩⟩]
def state41 : List Endpoint := [⟨379, true, (2701/20000)⟩, ⟨259, true, (2464/15625)⟩, ⟨169, true, (95123/500000)⟩, ⟨149, true, (149211/1000000)⟩, ⟨359, true, (140077/1000000)⟩, ⟨57, true, (88379/500000)⟩, ⟨59, true, (3037/31250)⟩, ⟨247, true, (166517/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 18, [26, 93, 80, 99, 8, 94, 65], ⟨46, true, (16029/125000)⟩⟩, ⟨.polynomial 19, [86, 94, 47, 97, 18, 95, 62], ⟨56, true, (155963/1000000)⟩⟩, ⟨.polynomial 22, [1, 20, 17, 102, 24, 91, 70], ⟨69, true, (136737/1000000)⟩⟩, ⟨.polynomial 69, [49, 94, 14, 56, 20, 92, 46], ⟨268, true, (135373/1000000)⟩⟩, ⟨.polynomial 23, [89, 92, 81, 95, 8, 93, 64], ⟨256, true, (19049/200000)⟩⟩, ⟨.polynomial 78, [82, 12, 8, 54, 87, 24, 32], ⟨145, true, (154951/1000000)⟩⟩, ⟨.polynomial 24, [54, 90, 87, 104, 101, 91, 69], ⟨17, true, (62287/250000)⟩⟩, ⟨.polynomial 25, [102, 24, 86, 105, 16, 91, 70], ⟨78, true, (3677/20000)⟩⟩]
def state42 : List Endpoint := [⟨78, true, (3677/20000)⟩, ⟨17, true, (62287/250000)⟩, ⟨145, true, (154951/1000000)⟩, ⟨256, true, (19049/200000)⟩, ⟨268, true, (135373/1000000)⟩, ⟨69, true, (136737/1000000)⟩, ⟨56, true, (155963/1000000)⟩, ⟨46, true, (16029/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 27, [24, 92, 49, 93, 89, 44, 71], ⟨167, true, (101519/500000)⟩⟩, ⟨.polynomial 29, [107, 88, 26, 104, 32, 92, 78], ⟨347, true, (65773/500000)⟩⟩, ⟨.polynomial 30, [24, 64, 36, 94, 102, 93, 54], ⟨257, true, (16437/125000)⟩⟩, ⟨.polynomial 32, [25, 13, 98, 99, 103, 26, 79], ⟨369, true, (99071/500000)⟩⟩, ⟨.polynomial 37, [108, 9, 0], ⟨39, true, (427879/1000000)⟩⟩, ⟨.polynomial 38, [108, 6, 94], ⟨14, true, (108787/250000)⟩⟩, ⟨.polynomial 40, [19, 6, 90], ⟨58, true, (56701/125000)⟩⟩, ⟨.polynomial 42, [22, 47, 93], ⟨249, true, (476791/1000000)⟩⟩]
def state43 : List Endpoint := [⟨249, true, (476791/1000000)⟩, ⟨58, true, (56701/125000)⟩, ⟨14, true, (108787/250000)⟩, ⟨39, true, (427879/1000000)⟩, ⟨369, true, (99071/500000)⟩, ⟨257, true, (16437/125000)⟩, ⟨347, true, (65773/500000)⟩, ⟨167, true, (101519/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨249, true, (476791/1000000)⟩, ⟨58, true, (56701/125000)⟩, ⟨14, true, (108787/250000)⟩, ⟨39, true, (427879/1000000)⟩, ⟨369, true, (99071/500000)⟩, ⟨257, true, (16437/125000)⟩, ⟨347, true, (65773/500000)⟩, ⟨167, true, (101519/500000)⟩, ⟨78, true, (3677/20000)⟩, ⟨145, true, (154951/1000000)⟩, ⟨256, true, (19049/200000)⟩, ⟨268, true, (135373/1000000)⟩, ⟨69, true, (136737/1000000)⟩, ⟨56, true, (155963/1000000)⟩, ⟨46, true, (16029/125000)⟩, ⟨379, true, (2701/20000)⟩, ⟨259, true, (2464/15625)⟩, ⟨169, true, (95123/500000)⟩, ⟨149, true, (149211/1000000)⟩, ⟨359, true, (140077/1000000)⟩, ⟨57, true, (88379/500000)⟩, ⟨59, true, (3037/31250)⟩, ⟨247, true, (166517/1000000)⟩, ⟨248, true, (3739/31250)⟩, ⟨235, true, (25541/125000)⟩, ⟨246, true, (7799/40000)⟩, ⟨239, true, (41023/200000)⟩, ⟨234, true, (30807/250000)⟩, ⟨469, true, (376151/1000000)⟩, ⟨358, true, (347467/1000000)⟩, ⟨49, true, (392161/1000000)⟩, ⟨38, true, (70021/200000)⟩, ⟨37, true, (91489/250000)⟩, ⟨124, true, (722947/1000000)⟩, ⟨237, true, (17257/125000)⟩, ⟨267, true, (27809/250000)⟩, ⟨467, true, (104861/1000000)⟩, ⟨158, true, (67219/200000)⟩, ⟨157, true, (30019/200000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 38, 39, 40, 42, 45, 49, 57, 62, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 43, [71, 35, 7], ⟨127, true, (203637/500000)⟩⟩, ⟨.polynomial 44, [72, 71, 18], ⟨129, true, (188123/500000)⟩⟩, ⟨.polynomial 45, [8, 68, 67], ⟨345, true, (158773/500000)⟩⟩, ⟨.polynomial 46, [9, 18, 63], ⟨349, true, (89899/250000)⟩⟩, ⟨.polynomial 79, [67, 40, 11], ⟨146, true, (400899/1000000)⟩⟩, ⟨.polynomial 50, [7, 57], ⟨15, true, (70823/500000)⟩⟩, ⟨.polynomial 71, [15], ⟨134, false, (845049/1000000)⟩⟩, ⟨.polynomial 52, [4], ⟨135, false, (341227/500000)⟩⟩]
def state44 : List Endpoint := [⟨135, false, (341227/500000)⟩, ⟨134, false, (845049/1000000)⟩, ⟨15, true, (70823/500000)⟩, ⟨146, true, (400899/1000000)⟩, ⟨349, true, (89899/250000)⟩, ⟨345, true, (158773/500000)⟩, ⟨129, true, (188123/500000)⟩, ⟨127, true, (203637/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 33, 22, 89, 39, 80, 76], ⟨368, true, (3313/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 20, 84, 90, 86, 31, 70], ⟨467, true, (105127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [64, 80, 22, 91, 42, 44, 25], ⟨367, true, (21741/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [63, 76, 31, 88, 42, 79, 40], ⟨378, true, (161951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [62, 7, 83, 37, 62], ⟨246, false, (377021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 8, 84, 38, 29, 77, 72], ⟨569, true, (6139/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [64, 77, 13, 36, 30, 78, 73], ⟨579, true, (24977/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 32, 85, 86, 48, 15], ⟨246, true, (195069/1000000)⟩⟩]
def state45 : List Endpoint := [⟨246, true, (195069/1000000)⟩, ⟨579, true, (24977/250000)⟩, ⟨569, true, (6139/50000)⟩, ⟨246, false, (377021/1000000)⟩, ⟨378, true, (161951/1000000)⟩, ⟨367, true, (21741/125000)⟩, ⟨467, true, (105127/1000000)⟩, ⟨368, true, (3313/20000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 33, 86, 87, 43, 85, 12], ⟨346, true, (218857/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [63, 34, 87, 88, 41, 84, 36], ⟨356, true, (215673/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 35, 88, 89, 68, 36], ⟨146, false, (70431/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [64, 84, 85, 25, 22, 49, 40], ⟨79, true, (207811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [65, 85, 86, 26, 93, 4, 30], ⟨267, true, (13951/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [66, 86, 87, 27, 47, 21, 37], ⟨279, true, (89/400)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [67, 87, 88, 28, 26, 50, 8], ⟨679, true, (22613/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [67, 81, 11, 89, 103, 24], ⟨57, true, (44217/250000)⟩⟩]
def state46 : List Endpoint := [⟨57, true, (44217/250000)⟩, ⟨679, true, (22613/125000)⟩, ⟨279, true, (89/400)⟩, ⟨267, true, (13951/125000)⟩, ⟨79, true, (207811/1000000)⟩, ⟨146, false, (70431/125000)⟩, ⟨356, true, (215673/1000000)⟩, ⟨346, true, (218857/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 31, 14, 87, 51, 98, 97], ⟨237, true, (34649/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 32, 15, 88, 58, 9], ⟨247, true, (167083/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 33, 16, 89, 75, 24, 96], ⟨279, false, (466851/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [66, 84, 85, 65, 40, 103, 102], ⟨67, true, (100509/1000000)⟩⟩, ⟨.polynomial 53, [7, 18], ⟨124, true, (144717/200000)⟩⟩, ⟨.polynomial 54, [107, 43, 12], ⟨34, true, (440089/1000000)⟩⟩, ⟨.polynomial 55, [108, 2, 19], ⟨37, true, (367437/1000000)⟩⟩, ⟨.polynomial 56, [109, 106, 22], ⟨38, true, (7033/20000)⟩⟩]
def state47 : List Endpoint := [⟨38, true, (7033/20000)⟩, ⟨37, true, (367437/1000000)⟩, ⟨34, true, (440089/1000000)⟩, ⟨124, true, (144717/200000)⟩, ⟨67, true, (100509/1000000)⟩, ⟨279, false, (466851/1000000)⟩, ⟨247, true, (167083/1000000)⟩, ⟨237, true, (34649/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨38, true, (7033/20000)⟩, ⟨37, true, (367437/1000000)⟩, ⟨34, true, (440089/1000000)⟩, ⟨124, true, (144717/200000)⟩, ⟨279, false, (466851/1000000)⟩, ⟨247, true, (167083/1000000)⟩, ⟨237, true, (34649/250000)⟩, ⟨57, true, (44217/250000)⟩, ⟨679, true, (22613/125000)⟩, ⟨279, true, (89/400)⟩, ⟨267, true, (13951/125000)⟩, ⟨79, true, (207811/1000000)⟩, ⟨146, false, (70431/125000)⟩, ⟨356, true, (215673/1000000)⟩, ⟨579, true, (24977/250000)⟩, ⟨246, false, (377021/1000000)⟩, ⟨378, true, (161951/1000000)⟩, ⟨467, true, (105127/1000000)⟩, ⟨135, false, (341227/500000)⟩, ⟨134, false, (845049/1000000)⟩, ⟨15, true, (70823/500000)⟩, ⟨345, true, (158773/500000)⟩, ⟨129, true, (188123/500000)⟩, ⟨14, true, (108787/250000)⟩, ⟨257, true, (16437/125000)⟩, ⟨167, true, (101519/500000)⟩, ⟨78, true, (3677/20000)⟩, ⟨145, true, (154951/1000000)⟩, ⟨256, true, (19049/200000)⟩, ⟨359, true, (140077/1000000)⟩, ⟨248, true, (3739/31250)⟩, ⟨158, true, (67219/200000)⟩, ⟨157, true, (30019/200000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 22, 24, 25, 26, 29, 30, 34, 37, 39, 40, 41, 42, 51, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [71, 11, 54], ⟨49, true, (393811/1000000)⟩⟩, ⟨.polynomial 58, [8, 27, 53], ⟨58, true, (226859/500000)⟩⟩, ⟨.polynomial 60, [7, 11, 56], ⟨249, true, (482583/1000000)⟩⟩, ⟨.polynomial 72, [68, 13, 28], ⟨127, true, (203823/500000)⟩⟩, ⟨.polynomial 63, [64, 20, 56], ⟨358, true, (347951/1000000)⟩⟩, ⟨.polynomial 73, [62, 22, 30], ⟨146, true, (80233/200000)⟩⟩, ⟨.polynomial 65, [23, 60, 14], ⟨469, true, (379031/1000000)⟩⟩, ⟨.polynomial 0, [75, 37, 73, 10, 48], ⟨234, true, (61883/500000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (61883/500000)⟩, ⟨469, true, (379031/1000000)⟩, ⟨146, true, (80233/200000)⟩, ⟨358, true, (347951/1000000)⟩, ⟨127, true, (203823/500000)⟩, ⟨249, true, (482583/1000000)⟩, ⟨58, true, (226859/500000)⟩, ⟨49, true, (393811/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [0, 30, 76, 5, 52], ⟨239, true, (3251/15625)⟩⟩, ⟨.polynomial 2, [12, 73, 6, 74, 49], ⟨246, true, (98057/500000)⟩⟩, ⟨.polynomial 4, [83, 5, 10, 71, 57], ⟨138, true, (60831/200000)⟩⟩, ⟨.polynomial 5, [79, 6, 77, 72, 48], ⟨235, true, (51131/250000)⟩⟩, ⟨.polynomial 67, [14, 68, 35, 74, 31], ⟨48, true, (48297/250000)⟩⟩, ⟨.polynomial 7, [5, 69, 16, 75, 32], ⟨248, true, (60247/500000)⟩⟩, ⟨.polynomial 68, [17, 31, 4, 71, 26], ⟨247, true, (83687/500000)⟩⟩, ⟨.polynomial 75, [89, 68, 35, 44, 33], ⟨59, true, (97277/1000000)⟩⟩]
def state49 : List Endpoint := [⟨59, true, (97277/1000000)⟩, ⟨247, true, (83687/500000)⟩, ⟨248, true, (60247/500000)⟩, ⟨48, true, (48297/250000)⟩, ⟨235, true, (51131/250000)⟩, ⟨138, true, (60831/200000)⟩, ⟨246, true, (98057/500000)⟩, ⟨239, true, (3251/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 8, [90, 68, 14, 76, 54], ⟨57, true, (176889/1000000)⟩⟩, ⟨.polynomial 10, [38, 70, 78, 75, 52], ⟨359, true, (70073/500000)⟩⟩, ⟨.polynomial 13, [21, 71, 40, 45, 60], ⟨149, true, (1901/12500)⟩⟩, ⟨.polynomial 76, [84, 12, 83, 13, 34], ⟨169, true, (192451/1000000)⟩⟩, ⟨.polynomial 77, [17, 73, 42, 78, 54], ⟨259, true, (15977/100000)⟩⟩, ⟨.polynomial 17, [81, 20, 35, 23, 3, 92, 67], ⟨379, true, (13569/100000)⟩⟩, ⟨.polynomial 18, [25, 91, 78, 97, 8, 92, 63], ⟨46, true, (64201/500000)⟩⟩, ⟨.polynomial 19, [84, 92, 54, 95, 18, 93, 60], ⟨56, true, (39007/250000)⟩⟩]
def state50 : List Endpoint := [⟨56, true, (39007/250000)⟩, ⟨46, true, (64201/500000)⟩, ⟨379, true, (13569/100000)⟩, ⟨259, true, (15977/100000)⟩, ⟨169, true, (192451/1000000)⟩, ⟨149, true, (1901/12500)⟩, ⟨359, true, (70073/500000)⟩, ⟨57, true, (176889/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 22, [1, 46, 17, 100, 23, 89, 68], ⟨69, true, (137997/1000000)⟩⟩, ⟨.polynomial 69, [56, 92, 14, 53, 20, 90, 43], ⟨268, true, (27133/200000)⟩⟩, ⟨.polynomial 23, [87, 90, 79, 93, 8, 91, 62], ⟨256, true, (47627/500000)⟩⟩, ⟨.polynomial 78, [80, 12, 8, 51, 85, 23, 31], ⟨145, true, (157383/1000000)⟩⟩, ⟨.polynomial 24, [51, 88, 85, 102, 99, 89, 67], ⟨17, true, (24917/100000)⟩⟩, ⟨.polynomial 25, [100, 24, 84, 103, 16, 89, 68], ⟨78, true, (7367/40000)⟩⟩, ⟨.polynomial 27, [24, 90, 47, 91, 87, 43, 69], ⟨167, true, (5093/25000)⟩⟩, ⟨.polynomial 29, [105, 86, 26, 102, 31, 90, 76], ⟨347, true, (131769/1000000)⟩⟩]
def state51 : List Endpoint := [⟨347, true, (131769/1000000)⟩, ⟨167, true, (5093/25000)⟩, ⟨78, true, (7367/40000)⟩, ⟨17, true, (24917/100000)⟩, ⟨145, true, (157383/1000000)⟩, ⟨256, true, (47627/500000)⟩, ⟨268, true, (27133/200000)⟩, ⟨69, true, (137997/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 30, [24, 64, 35, 92, 100, 91, 51], ⟨257, true, (827/6250)⟩⟩, ⟨.polynomial 32, [25, 13, 96, 97, 101, 26, 77], ⟨369, true, (39899/200000)⟩⟩, ⟨.polynomial 37, [106, 9, 0], ⟨39, true, (107623/250000)⟩⟩, ⟨.polynomial 38, [106, 6, 92], ⟨14, true, (43517/100000)⟩⟩, ⟨.polynomial 40, [19, 6, 88], ⟨58, true, (28379/62500)⟩⟩, ⟨.polynomial 42, [22, 46, 91], ⟨249, true, (241437/500000)⟩⟩, ⟨.polynomial 43, [103, 48, 7], ⟨127, true, (51041/125000)⟩⟩, ⟨.polynomial 44, [104, 103, 19], ⟨129, true, (378451/1000000)⟩⟩]
def state52 : List Endpoint := [⟨129, true, (378451/1000000)⟩, ⟨127, true, (51041/125000)⟩, ⟨249, true, (241437/500000)⟩, ⟨58, true, (28379/62500)⟩, ⟨14, true, (43517/100000)⟩, ⟨39, true, (107623/250000)⟩, ⟨369, true, (39899/200000)⟩, ⟨257, true, (827/6250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨129, true, (378451/1000000)⟩, ⟨127, true, (51041/125000)⟩, ⟨249, true, (241437/500000)⟩, ⟨58, true, (28379/62500)⟩, ⟨14, true, (43517/100000)⟩, ⟨39, true, (107623/250000)⟩, ⟨369, true, (39899/200000)⟩, ⟨257, true, (827/6250)⟩, ⟨347, true, (131769/1000000)⟩, ⟨167, true, (5093/25000)⟩, ⟨78, true, (7367/40000)⟩, ⟨145, true, (157383/1000000)⟩, ⟨256, true, (47627/500000)⟩, ⟨268, true, (27133/200000)⟩, ⟨69, true, (137997/1000000)⟩, ⟨56, true, (39007/250000)⟩, ⟨46, true, (64201/500000)⟩, ⟨379, true, (13569/100000)⟩, ⟨259, true, (15977/100000)⟩, ⟨169, true, (192451/1000000)⟩, ⟨149, true, (1901/12500)⟩, ⟨359, true, (70073/500000)⟩, ⟨57, true, (176889/1000000)⟩, ⟨59, true, (97277/1000000)⟩, ⟨247, true, (83687/500000)⟩, ⟨248, true, (60247/500000)⟩, ⟨235, true, (51131/250000)⟩, ⟨246, true, (98057/500000)⟩, ⟨239, true, (3251/15625)⟩, ⟨234, true, (61883/500000)⟩, ⟨469, true, (379031/1000000)⟩, ⟨358, true, (347951/1000000)⟩, ⟨49, true, (393811/1000000)⟩, ⟨38, true, (7033/20000)⟩, ⟨37, true, (367437/1000000)⟩, ⟨124, true, (144717/200000)⟩, ⟨237, true, (34649/250000)⟩, ⟨467, true, (105127/1000000)⟩, ⟨158, true, (67219/200000)⟩, ⟨157, true, (30019/200000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 39, 40, 41, 43, 46, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [8, 67, 66], ⟨345, true, (317769/1000000)⟩⟩, ⟨.polynomial 46, [9, 18, 62], ⟨349, true, (360459/1000000)⟩⟩, ⟨.polynomial 79, [66, 39, 11], ⟨146, true, (401847/1000000)⟩⟩, ⟨.polynomial 50, [7, 56], ⟨15, true, (141653/1000000)⟩⟩, ⟨.polynomial 71, [15], ⟨134, false, (842617/1000000)⟩⟩, ⟨.polynomial 52, [4], ⟨135, false, (682231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 33, 22, 88, 39, 79, 75], ⟨368, true, (83257/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 20, 83, 89, 85, 31, 69], ⟨467, true, (26317/250000)⟩⟩]
def state53 : List Endpoint := [⟨467, true, (26317/250000)⟩, ⟨368, true, (83257/500000)⟩, ⟨135, false, (682231/1000000)⟩, ⟨134, false, (842617/1000000)⟩, ⟨15, true, (141653/1000000)⟩, ⟨146, true, (401847/1000000)⟩, ⟨349, true, (360459/1000000)⟩, ⟨345, true, (317769/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 79, 22, 90, 42, 44, 25], ⟨367, true, (17469/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [62, 75, 31, 87, 42, 78, 40], ⟨378, true, (10139/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [61, 7, 82, 37, 61], ⟨246, false, (376073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 8, 83, 38, 29, 76, 71], ⟨569, true, (3869/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 76, 13, 36, 30, 77, 72], ⟨579, true, (100129/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [60, 32, 84, 85, 48, 15], ⟨246, true, (196161/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [61, 33, 85, 86, 43, 84, 12], ⟨346, true, (219361/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [62, 34, 86, 87, 41, 83, 36], ⟨356, true, (216021/1000000)⟩⟩]
def state54 : List Endpoint := [⟨356, true, (216021/1000000)⟩, ⟨346, true, (219361/1000000)⟩, ⟨246, true, (196161/1000000)⟩, ⟨579, true, (100129/1000000)⟩, ⟨569, true, (3869/31250)⟩, ⟨246, false, (376073/1000000)⟩, ⟨378, true, (10139/62500)⟩, ⟨367, true, (17469/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 35, 87, 88, 67, 36], ⟨146, false, (281491/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [63, 83, 84, 25, 22, 49, 40], ⟨79, true, (1669/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [64, 84, 85, 26, 92, 4, 30], ⟨267, true, (27951/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [65, 85, 86, 27, 47, 21, 37], ⟨279, true, (112719/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [66, 86, 87, 28, 26, 50, 8], ⟨679, true, (182317/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [66, 80, 11, 88, 102, 24], ⟨57, true, (176953/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 31, 14, 86, 51, 97, 96], ⟨237, true, (138911/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 32, 15, 87, 58, 9], ⟨247, true, (83851/500000)⟩⟩]
def state55 : List Endpoint := [⟨247, true, (83851/500000)⟩, ⟨237, true, (138911/1000000)⟩, ⟨57, true, (176953/1000000)⟩, ⟨679, true, (182317/1000000)⟩, ⟨279, true, (112719/500000)⟩, ⟨267, true, (27951/250000)⟩, ⟨79, true, (1669/8000)⟩, ⟨146, false, (281491/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 33, 16, 88, 74, 24, 95], ⟨279, false, (116453/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 83, 84, 64, 40, 102, 101], ⟨67, true, (25129/250000)⟩⟩, ⟨.polynomial 53, [7, 18], ⟨124, true, (361961/500000)⟩⟩, ⟨.polynomial 80, [109, 43, 13], ⟨24, true, (417563/1000000)⟩⟩, ⟨.polynomial 54, [107, 44, 13], ⟨34, true, (440763/1000000)⟩⟩, ⟨.polynomial 55, [108, 3, 20], ⟨37, true, (184103/500000)⟩⟩, ⟨.polynomial 56, [109, 106, 23], ⟨38, true, (176257/500000)⟩⟩, ⟨.polynomial 57, [109, 13, 92], ⟨49, true, (3157/8000)⟩⟩]
def state56 : List Endpoint := [⟨49, true, (3157/8000)⟩, ⟨38, true, (176257/500000)⟩, ⟨37, true, (184103/500000)⟩, ⟨34, true, (440763/1000000)⟩, ⟨24, true, (417563/1000000)⟩, ⟨124, true, (361961/500000)⟩, ⟨67, true, (25129/250000)⟩, ⟨279, false, (116453/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨49, true, (3157/8000)⟩, ⟨38, true, (176257/500000)⟩, ⟨37, true, (184103/500000)⟩, ⟨34, true, (440763/1000000)⟩, ⟨24, true, (417563/1000000)⟩, ⟨124, true, (361961/500000)⟩, ⟨279, false, (116453/250000)⟩, ⟨247, true, (83851/500000)⟩, ⟨237, true, (138911/1000000)⟩, ⟨57, true, (176953/1000000)⟩, ⟨679, true, (182317/1000000)⟩, ⟨279, true, (112719/500000)⟩, ⟨267, true, (27951/250000)⟩, ⟨146, false, (281491/500000)⟩, ⟨356, true, (216021/1000000)⟩, ⟨579, true, (100129/1000000)⟩, ⟨246, false, (376073/1000000)⟩, ⟨378, true, (10139/62500)⟩, ⟨467, true, (26317/250000)⟩, ⟨135, false, (682231/1000000)⟩, ⟨134, false, (842617/1000000)⟩, ⟨15, true, (141653/1000000)⟩, ⟨345, true, (317769/1000000)⟩, ⟨129, true, (378451/1000000)⟩, ⟨14, true, (43517/100000)⟩, ⟨257, true, (827/6250)⟩, ⟨167, true, (5093/25000)⟩, ⟨78, true, (7367/40000)⟩, ⟨145, true, (157383/1000000)⟩, ⟨256, true, (47627/500000)⟩, ⟨359, true, (70073/500000)⟩, ⟨248, true, (60247/500000)⟩, ⟨158, true, (67219/200000)⟩, ⟨157, true, (30019/200000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 22, 24, 26, 27, 28, 31, 32, 36, 39, 41, 42, 43, 44, 53, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [9, 27, 53], ⟨58, true, (28383/62500)⟩⟩, ⟨.polynomial 60, [8, 12, 56], ⟨249, true, (24307/50000)⟩⟩, ⟨.polynomial 72, [68, 14, 28], ⟨127, true, (102131/250000)⟩⟩, ⟨.polynomial 63, [64, 20, 56], ⟨358, true, (5441/15625)⟩⟩, ⟨.polynomial 73, [62, 22, 30], ⟨146, true, (100497/250000)⟩⟩, ⟨.polynomial 65, [23, 60, 15], ⟨469, true, (76117/200000)⟩⟩, ⟨.polynomial 0, [75, 37, 73, 11, 48], ⟨234, true, (24819/200000)⟩⟩, ⟨.polynomial 1, [0, 30, 76, 5, 52], ⟨239, true, (10483/50000)⟩⟩]
def state57 : List Endpoint := [⟨239, true, (10483/50000)⟩, ⟨234, true, (24819/200000)⟩, ⟨469, true, (76117/200000)⟩, ⟨146, true, (100497/250000)⟩, ⟨358, true, (5441/15625)⟩, ⟨127, true, (102131/250000)⟩, ⟨249, true, (24307/50000)⟩, ⟨58, true, (28383/62500)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 2, [13, 73, 6, 74, 49], ⟨246, true, (196747/1000000)⟩⟩, ⟨.polynomial 4, [83, 5, 10, 71, 57], ⟨138, true, (152357/500000)⟩⟩, ⟨.polynomial 5, [79, 6, 77, 72, 48], ⟨235, true, (102317/500000)⟩⟩, ⟨.polynomial 81, [15, 68, 35, 42, 56], ⟨48, true, (193973/1000000)⟩⟩, ⟨.polynomial 7, [5, 69, 17, 75, 32], ⟨248, true, (30247/250000)⟩⟩, ⟨.polynomial 68, [18, 31, 4, 71, 26], ⟨247, true, (83931/500000)⟩⟩, ⟨.polynomial 75, [89, 68, 35, 44, 33], ⟨59, true, (3893/40000)⟩⟩, ⟨.polynomial 8, [90, 68, 14, 76, 54], ⟨57, true, (35393/200000)⟩⟩]
def state58 : List Endpoint := [⟨57, true, (35393/200000)⟩, ⟨59, true, (3893/40000)⟩, ⟨247, true, (83931/500000)⟩, ⟨248, true, (30247/250000)⟩, ⟨48, true, (193973/1000000)⟩, ⟨235, true, (102317/500000)⟩, ⟨138, true, (152357/500000)⟩, ⟨246, true, (196747/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 10, [38, 70, 78, 75, 52], ⟨359, true, (70093/500000)⟩⟩, ⟨.polynomial 13, [22, 71, 40, 45, 60], ⟨149, true, (153647/1000000)⟩⟩, ⟨.polynomial 76, [84, 12, 83, 13, 34], ⟨169, true, (48381/250000)⟩⟩, ⟨.polynomial 77, [17, 73, 42, 78, 54], ⟨259, true, (80421/500000)⟩⟩, ⟨.polynomial 17, [81, 20, 35, 23, 3, 92, 67], ⟨379, true, (34011/250000)⟩⟩, ⟨.polynomial 18, [26, 91, 78, 97, 8, 92, 63], ⟨46, true, (128497/1000000)⟩⟩, ⟨.polynomial 19, [84, 92, 54, 95, 18, 93, 60], ⟨56, true, (31213/200000)⟩⟩, ⟨.polynomial 22, [1, 46, 17, 100, 23, 89, 68], ⟨69, true, (138617/1000000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (138617/1000000)⟩, ⟨56, true, (31213/200000)⟩, ⟨46, true, (128497/1000000)⟩, ⟨379, true, (34011/250000)⟩, ⟨259, true, (80421/500000)⟩, ⟨169, true, (48381/250000)⟩, ⟨149, true, (153647/1000000)⟩, ⟨359, true, (70093/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [56, 92, 14, 53, 20, 90, 43], ⟨268, true, (135829/1000000)⟩⟩, ⟨.polynomial 23, [87, 90, 79, 93, 8, 91, 62], ⟨256, true, (4763/50000)⟩⟩, ⟨.polynomial 78, [80, 12, 8, 51, 85, 23, 32], ⟨145, true, (158721/1000000)⟩⟩, ⟨.polynomial 24, [51, 88, 85, 102, 99, 89, 67], ⟨17, true, (124587/500000)⟩⟩, ⟨.polynomial 25, [100, 24, 84, 103, 16, 89, 68], ⟨78, true, (92181/500000)⟩⟩, ⟨.polynomial 27, [24, 90, 47, 91, 87, 43, 69], ⟨167, true, (102027/500000)⟩⟩, ⟨.polynomial 29, [105, 86, 26, 102, 31, 90, 76], ⟨347, true, (65947/500000)⟩⟩, ⟨.polynomial 30, [24, 64, 36, 92, 100, 91, 51], ⟨257, true, (132797/1000000)⟩⟩]
def state60 : List Endpoint := [⟨257, true, (132797/1000000)⟩, ⟨347, true, (65947/500000)⟩, ⟨167, true, (102027/500000)⟩, ⟨78, true, (92181/500000)⟩, ⟨17, true, (124587/500000)⟩, ⟨145, true, (158721/1000000)⟩, ⟨256, true, (4763/50000)⟩, ⟨268, true, (135829/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 82, [37, 47, 14, 0, 55, 92, 76], ⟨157, true, (150337/1000000)⟩⟩, ⟨.polynomial 32, [26, 14, 97, 98, 102, 27, 78], ⟨369, true, (200219/1000000)⟩⟩, ⟨.polynomial 37, [107, 10, 0], ⟨39, true, (107959/250000)⟩⟩, ⟨.polynomial 38, [107, 7, 93], ⟨14, true, (217587/500000)⟩⟩, ⟨.polynomial 40, [20, 7, 89], ⟨58, true, (454327/1000000)⟩⟩, ⟨.polynomial 42, [23, 48, 92], ⟨249, true, (4863/10000)⟩⟩, ⟨.polynomial 43, [104, 50, 8], ⟨127, true, (204429/500000)⟩⟩, ⟨.polynomial 44, [105, 104, 20], ⟨129, true, (94881/250000)⟩⟩]
def state61 : List Endpoint := [⟨129, true, (94881/250000)⟩, ⟨127, true, (204429/500000)⟩, ⟨249, true, (4863/10000)⟩, ⟨58, true, (454327/1000000)⟩, ⟨14, true, (217587/500000)⟩, ⟨39, true, (107959/250000)⟩, ⟨369, true, (200219/1000000)⟩, ⟨157, true, (150337/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨129, true, (94881/250000)⟩, ⟨127, true, (204429/500000)⟩, ⟨249, true, (4863/10000)⟩, ⟨58, true, (454327/1000000)⟩, ⟨14, true, (217587/500000)⟩, ⟨39, true, (107959/250000)⟩, ⟨369, true, (200219/1000000)⟩, ⟨157, true, (150337/1000000)⟩, ⟨257, true, (132797/1000000)⟩, ⟨347, true, (65947/500000)⟩, ⟨167, true, (102027/500000)⟩, ⟨78, true, (92181/500000)⟩, ⟨145, true, (158721/1000000)⟩, ⟨256, true, (4763/50000)⟩, ⟨268, true, (135829/1000000)⟩, ⟨69, true, (138617/1000000)⟩, ⟨56, true, (31213/200000)⟩, ⟨46, true, (128497/1000000)⟩, ⟨379, true, (34011/250000)⟩, ⟨259, true, (80421/500000)⟩, ⟨169, true, (48381/250000)⟩, ⟨149, true, (153647/1000000)⟩, ⟨359, true, (70093/500000)⟩, ⟨57, true, (35393/200000)⟩, ⟨59, true, (3893/40000)⟩, ⟨247, true, (83931/500000)⟩, ⟨248, true, (30247/250000)⟩, ⟨235, true, (102317/500000)⟩, ⟨246, true, (196747/1000000)⟩, ⟨239, true, (10483/50000)⟩, ⟨234, true, (24819/200000)⟩, ⟨469, true, (76117/200000)⟩, ⟨358, true, (5441/15625)⟩, ⟨49, true, (3157/8000)⟩, ⟨38, true, (176257/500000)⟩, ⟨37, true, (184103/500000)⟩, ⟨124, true, (361961/500000)⟩, ⟨237, true, (138911/1000000)⟩, ⟨467, true, (26317/250000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 36, 40, 41, 42, 45, 48, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 45, [9, 66, 65], ⟨345, true, (158947/500000)⟩⟩, ⟨.polynomial 46, [10, 19, 61], ⟨349, true, (180469/500000)⟩⟩, ⟨.polynomial 79, [65, 40, 12], ⟨146, true, (201161/500000)⟩⟩, ⟨.polynomial 49, [10, 61, 60], ⟨158, true, (336337/1000000)⟩⟩, ⟨.polynomial 50, [8, 56], ⟨15, true, (70827/500000)⟩⟩, ⟨.polynomial 71, [17], ⟨134, false, (841279/1000000)⟩⟩, ⟨.polynomial 52, [5], ⟨135, false, (341053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 35, 24, 88, 41, 79, 75], ⟨368, true, (166997/1000000)⟩⟩]
def state62 : List Endpoint := [⟨368, true, (166997/1000000)⟩, ⟨135, false, (341053/500000)⟩, ⟨134, false, (841279/1000000)⟩, ⟨15, true, (70827/500000)⟩, ⟨158, true, (336337/1000000)⟩, ⟨146, true, (201161/500000)⟩, ⟨349, true, (180469/500000)⟩, ⟨345, true, (158947/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 22, 83, 89, 85, 33, 69], ⟨467, true, (105349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 79, 24, 90, 44, 46, 27], ⟨367, true, (87553/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [62, 75, 33, 87, 44, 78, 42], ⟨378, true, (162377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [61, 8, 82, 39, 61], ⟨246, false, (187799/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 9, 83, 40, 31, 76, 71], ⟨569, true, (124339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 76, 14, 38, 32, 77, 72], ⟨579, true, (25061/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [60, 34, 84, 85, 50, 16], ⟨246, true, (196773/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [61, 35, 85, 86, 45, 84, 13], ⟨346, true, (219661/1000000)⟩⟩]
def state63 : List Endpoint := [⟨346, true, (219661/1000000)⟩, ⟨246, true, (196773/1000000)⟩, ⟨579, true, (25061/250000)⟩, ⟨569, true, (124339/1000000)⟩, ⟨246, false, (187799/500000)⟩, ⟨378, true, (162377/1000000)⟩, ⟨367, true, (87553/500000)⟩, ⟨467, true, (105349/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [62, 36, 86, 87, 43, 83, 38], ⟨356, true, (216199/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 37, 87, 88, 67, 38], ⟨146, false, (562727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [63, 83, 84, 27, 23, 51, 42], ⟨79, true, (209037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [64, 84, 85, 28, 92, 4, 32], ⟨267, true, (22383/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [65, 85, 86, 29, 49, 22, 39], ⟨279, true, (227019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [66, 86, 87, 30, 27, 52, 8], ⟨679, true, (183063/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [66, 80, 11, 88, 102, 25], ⟨57, true, (88501/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 33, 14, 86, 53, 97, 96], ⟨237, true, (17387/125000)⟩⟩]
def state64 : List Endpoint := [⟨237, true, (17387/125000)⟩, ⟨57, true, (88501/500000)⟩, ⟨679, true, (183063/1000000)⟩, ⟨279, true, (227019/1000000)⟩, ⟨267, true, (22383/200000)⟩, ⟨79, true, (209037/1000000)⟩, ⟨146, false, (562727/1000000)⟩, ⟨356, true, (216199/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 34, 15, 87, 60, 9], ⟨247, true, (84023/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 35, 16, 88, 74, 25, 95], ⟨279, false, (465259/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 83, 84, 33, 42, 102, 101], ⟨67, true, (100521/1000000)⟩⟩, ⟨.polynomial 53, [7, 18], ⟨124, true, (362057/500000)⟩⟩, ⟨.polynomial 80, [109, 45, 13], ⟨24, true, (41827/100000)⟩⟩, ⟨.polynomial 54, [107, 46, 13], ⟨34, true, (220579/500000)⟩⟩, ⟨.polynomial 55, [108, 3, 20], ⟨37, true, (368627/1000000)⟩⟩, ⟨.polynomial 56, [109, 106, 23], ⟨38, true, (352997/1000000)⟩⟩]
def state65 : List Endpoint := [⟨38, true, (352997/1000000)⟩, ⟨37, true, (368627/1000000)⟩, ⟨34, true, (220579/500000)⟩, ⟨24, true, (41827/100000)⟩, ⟨124, true, (362057/500000)⟩, ⟨67, true, (100521/1000000)⟩, ⟨279, false, (465259/1000000)⟩, ⟨247, true, (84023/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨38, true, (352997/1000000)⟩, ⟨37, true, (368627/1000000)⟩, ⟨34, true, (220579/500000)⟩, ⟨24, true, (41827/100000)⟩, ⟨124, true, (362057/500000)⟩, ⟨279, false, (465259/1000000)⟩, ⟨247, true, (84023/500000)⟩, ⟨237, true, (17387/125000)⟩, ⟨57, true, (88501/500000)⟩, ⟨679, true, (183063/1000000)⟩, ⟨279, true, (227019/1000000)⟩, ⟨267, true, (22383/200000)⟩, ⟨79, true, (209037/1000000)⟩, ⟨146, false, (562727/1000000)⟩, ⟨356, true, (216199/1000000)⟩, ⟨579, true, (25061/250000)⟩, ⟨246, false, (187799/500000)⟩, ⟨378, true, (162377/1000000)⟩, ⟨467, true, (105349/1000000)⟩, ⟨135, false, (341053/500000)⟩, ⟨134, false, (841279/1000000)⟩, ⟨15, true, (70827/500000)⟩, ⟨158, true, (336337/1000000)⟩, ⟨345, true, (158947/500000)⟩, ⟨129, true, (94881/250000)⟩, ⟨14, true, (217587/500000)⟩, ⟨157, true, (150337/1000000)⟩, ⟨257, true, (132797/1000000)⟩, ⟨167, true, (102027/500000)⟩, ⟨78, true, (92181/500000)⟩, ⟨145, true, (158721/1000000)⟩, ⟨256, true, (4763/50000)⟩, ⟨359, true, (70093/500000)⟩, ⟨248, true, (30247/250000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 23, 25, 26, 27, 28, 31, 32, 36, 39, 40, 42, 43, 44, 45, 54, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 57, [72, 12, 55], ⟨49, true, (395037/1000000)⟩⟩, ⟨.polynomial 58, [9, 30, 54], ⟨58, true, (113591/250000)⟩⟩, ⟨.polynomial 60, [8, 12, 57], ⟨249, true, (97613/200000)⟩⟩, ⟨.polynomial 72, [69, 14, 31], ⟨127, true, (408969/1000000)⟩⟩, ⟨.polynomial 63, [65, 21, 57], ⟨358, true, (348377/1000000)⟩⟩, ⟨.polynomial 73, [63, 23, 33], ⟨146, true, (402403/1000000)⟩⟩, ⟨.polynomial 65, [24, 61, 15], ⟨469, true, (95353/250000)⟩⟩, ⟨.polynomial 0, [76, 40, 74, 11, 49], ⟨234, true, (62143/500000)⟩⟩]
def state66 : List Endpoint := [⟨234, true, (62143/500000)⟩, ⟨469, true, (95353/250000)⟩, ⟨146, true, (402403/1000000)⟩, ⟨358, true, (348377/1000000)⟩, ⟨127, true, (408969/1000000)⟩, ⟨249, true, (97613/200000)⟩, ⟨58, true, (113591/250000)⟩, ⟨49, true, (395037/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 1, [0, 32, 77, 5, 53], ⟨239, true, (13157/62500)⟩⟩, ⟨.polynomial 2, [13, 74, 6, 75, 50], ⟨246, true, (197091/1000000)⟩⟩, ⟨.polynomial 4, [84, 5, 10, 72, 58], ⟨138, true, (76257/250000)⟩⟩, ⟨.polynomial 5, [80, 6, 78, 73, 49], ⟨235, true, (25587/125000)⟩⟩, ⟨.polynomial 81, [15, 69, 37, 45, 57], ⟨48, true, (194447/1000000)⟩⟩, ⟨.polynomial 7, [5, 70, 17, 76, 33], ⟨248, true, (24253/200000)⟩⟩, ⟨.polynomial 68, [18, 32, 4, 72, 27], ⟨247, true, (33627/200000)⟩⟩, ⟨.polynomial 75, [90, 69, 36, 47, 34], ⟨59, true, (97351/1000000)⟩⟩]
def state67 : List Endpoint := [⟨59, true, (97351/1000000)⟩, ⟨247, true, (33627/200000)⟩, ⟨248, true, (24253/200000)⟩, ⟨48, true, (194447/1000000)⟩, ⟨235, true, (25587/125000)⟩, ⟨138, true, (76257/250000)⟩, ⟨246, true, (197091/1000000)⟩, ⟨239, true, (13157/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 8, [91, 69, 14, 77, 55], ⟨57, true, (11063/62500)⟩⟩, ⟨.polynomial 10, [40, 71, 79, 76, 53], ⟨359, true, (8763/62500)⟩⟩, ⟨.polynomial 13, [22, 72, 42, 48, 61], ⟨149, true, (19311/125000)⟩⟩, ⟨.polynomial 76, [85, 12, 84, 13, 35], ⟨169, true, (48519/250000)⟩⟩, ⟨.polynomial 77, [17, 74, 44, 79, 55], ⟨259, true, (161399/1000000)⟩⟩, ⟨.polynomial 17, [82, 20, 36, 23, 3, 93, 68], ⟨379, true, (136233/1000000)⟩⟩, ⟨.polynomial 18, [26, 92, 79, 98, 8, 93, 64], ⟨46, true, (128551/1000000)⟩⟩, ⟨.polynomial 19, [85, 93, 45, 96, 18, 94, 61], ⟨56, true, (78059/500000)⟩⟩]
def state68 : List Endpoint := [⟨56, true, (78059/500000)⟩, ⟨46, true, (128551/1000000)⟩, ⟨379, true, (136233/1000000)⟩, ⟨259, true, (161399/1000000)⟩, ⟨169, true, (48519/250000)⟩, ⟨149, true, (19311/125000)⟩, ⟨359, true, (8763/62500)⟩, ⟨57, true, (11063/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 22, [1, 48, 17, 101, 23, 90, 69], ⟨69, true, (138931/1000000)⟩⟩, ⟨.polynomial 69, [47, 93, 14, 56, 20, 91, 44], ⟨268, true, (67977/500000)⟩⟩, ⟨.polynomial 23, [88, 91, 80, 94, 8, 92, 63], ⟨256, true, (95263/1000000)⟩⟩, ⟨.polynomial 78, [81, 12, 8, 54, 86, 23, 32], ⟨145, true, (159451/1000000)⟩⟩, ⟨.polynomial 24, [53, 89, 86, 103, 100, 90, 68], ⟨17, true, (9967/40000)⟩⟩, ⟨.polynomial 25, [101, 24, 85, 104, 16, 90, 69], ⟨78, true, (184473/1000000)⟩⟩, ⟨.polynomial 27, [24, 91, 48, 92, 88, 44, 70], ⟨167, true, (25529/125000)⟩⟩, ⟨.polynomial 29, [106, 87, 26, 103, 31, 91, 77], ⟨347, true, (32991/250000)⟩⟩]
def state69 : List Endpoint := [⟨347, true, (32991/250000)⟩, ⟨167, true, (25529/125000)⟩, ⟨78, true, (184473/1000000)⟩, ⟨17, true, (9967/40000)⟩, ⟨145, true, (159451/1000000)⟩, ⟨256, true, (95263/1000000)⟩, ⟨268, true, (67977/500000)⟩, ⟨69, true, (138931/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 30, [24, 58, 36, 93, 101, 92, 52], ⟨257, true, (1331/10000)⟩⟩, ⟨.polynomial 82, [37, 48, 14, 0, 57, 93, 77], ⟨157, true, (3769/25000)⟩⟩, ⟨.polynomial 32, [26, 14, 98, 99, 103, 27, 79], ⟨369, true, (40121/200000)⟩⟩, ⟨.polynomial 37, [108, 10, 0], ⟨39, true, (54067/125000)⟩⟩, ⟨.polynomial 38, [108, 7, 94], ⟨14, true, (17407/40000)⟩⟩, ⟨.polynomial 40, [20, 7, 90], ⟨58, true, (454481/1000000)⟩⟩, ⟨.polynomial 42, [23, 48, 93], ⟨249, true, (244077/500000)⟩⟩, ⟨.polynomial 43, [105, 50, 8], ⟨127, true, (409147/1000000)⟩⟩]
def state70 : List Endpoint := [⟨127, true, (409147/1000000)⟩, ⟨249, true, (244077/500000)⟩, ⟨58, true, (454481/1000000)⟩, ⟨14, true, (17407/40000)⟩, ⟨39, true, (54067/125000)⟩, ⟨369, true, (40121/200000)⟩, ⟨157, true, (3769/25000)⟩, ⟨257, true, (1331/10000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨127, true, (409147/1000000)⟩, ⟨249, true, (244077/500000)⟩, ⟨58, true, (454481/1000000)⟩, ⟨14, true, (17407/40000)⟩, ⟨39, true, (54067/125000)⟩, ⟨369, true, (40121/200000)⟩, ⟨157, true, (3769/25000)⟩, ⟨347, true, (32991/250000)⟩, ⟨167, true, (25529/125000)⟩, ⟨78, true, (184473/1000000)⟩, ⟨145, true, (159451/1000000)⟩, ⟨256, true, (95263/1000000)⟩, ⟨268, true, (67977/500000)⟩, ⟨69, true, (138931/1000000)⟩, ⟨56, true, (78059/500000)⟩, ⟨46, true, (128551/1000000)⟩, ⟨379, true, (136233/1000000)⟩, ⟨259, true, (161399/1000000)⟩, ⟨169, true, (48519/250000)⟩, ⟨149, true, (19311/125000)⟩, ⟨359, true, (8763/62500)⟩, ⟨57, true, (11063/62500)⟩, ⟨59, true, (97351/1000000)⟩, ⟨247, true, (33627/200000)⟩, ⟨248, true, (24253/200000)⟩, ⟨235, true, (25587/125000)⟩, ⟨246, true, (197091/1000000)⟩, ⟨239, true, (13157/62500)⟩, ⟨234, true, (62143/500000)⟩, ⟨469, true, (95353/250000)⟩, ⟨358, true, (348377/1000000)⟩, ⟨49, true, (395037/1000000)⟩, ⟨38, true, (352997/1000000)⟩, ⟨37, true, (368627/1000000)⟩, ⟨124, true, (362057/500000)⟩, ⟨237, true, (17387/125000)⟩, ⟨467, true, (105349/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 39, 40, 41, 44, 47, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 44, [69, 68, 18], ⟨129, true, (95019/250000)⟩⟩, ⟨.polynomial 45, [8, 65, 64], ⟨345, true, (79491/250000)⟩⟩, ⟨.polynomial 46, [9, 18, 60], ⟨349, true, (361197/1000000)⟩⟩, ⟨.polynomial 79, [64, 39, 11], ⟨146, true, (402581/1000000)⟩⟩, ⟨.polynomial 49, [10, 60, 59], ⟨158, true, (8419/25000)⟩⟩, ⟨.polynomial 71, [15], ⟨134, false, (840549/1000000)⟩⟩, ⟨.polynomial 52, [4], ⟨135, false, (170509/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 33, 22, 86, 39, 77, 73], ⟨368, true, (33453/200000)⟩⟩]
def state71 : List Endpoint := [⟨368, true, (33453/200000)⟩, ⟨135, false, (170509/250000)⟩, ⟨134, false, (840549/1000000)⟩, ⟨158, true, (8419/25000)⟩, ⟨146, true, (402581/1000000)⟩, ⟨349, true, (361197/1000000)⟩, ⟨345, true, (79491/250000)⟩, ⟨129, true, (95019/250000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [61, 20, 81, 87, 83, 31, 67], ⟨467, true, (52697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 77, 22, 88, 42, 44, 25], ⟨367, true, (87667/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 73, 31, 85, 42, 76, 40], ⟨378, true, (162463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [59, 7, 80, 37, 59], ⟨246, false, (375339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 8, 81, 38, 29, 74, 69], ⟨569, true, (124617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 74, 13, 36, 30, 75, 70], ⟨579, true, (100303/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 32, 82, 83, 48, 15], ⟨246, true, (98553/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 33, 83, 84, 43, 82, 12], ⟨346, true, (27479/125000)⟩⟩]
def state72 : List Endpoint := [⟨346, true, (27479/125000)⟩, ⟨246, true, (98553/500000)⟩, ⟨579, true, (100303/1000000)⟩, ⟨569, true, (124617/1000000)⟩, ⟨246, false, (375339/1000000)⟩, ⟨378, true, (162463/1000000)⟩, ⟨367, true, (87667/500000)⟩, ⟨467, true, (52697/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [60, 34, 84, 85, 41, 81, 36], ⟨356, true, (216293/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [61, 35, 85, 86, 65, 36], ⟨146, false, (56259/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [61, 81, 82, 25, 22, 49, 40], ⟨79, true, (209251/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [62, 82, 83, 26, 90, 4, 30], ⟨267, true, (4479/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [63, 83, 84, 27, 47, 21, 37], ⟨279, true, (227857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [64, 84, 85, 28, 26, 50, 8], ⟨679, true, (183457/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [64, 78, 11, 86, 100, 24], ⟨57, true, (17703/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 31, 14, 84, 51, 95, 94], ⟨237, true, (69601/500000)⟩⟩]
def state73 : List Endpoint := [⟨237, true, (69601/500000)⟩, ⟨57, true, (17703/100000)⟩, ⟨679, true, (183457/1000000)⟩, ⟨279, true, (227857/1000000)⟩, ⟨267, true, (4479/40000)⟩, ⟨79, true, (209251/1000000)⟩, ⟨146, false, (56259/100000)⟩, ⟨356, true, (216293/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 32, 15, 85, 58, 9], ⟨247, true, (42059/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 80, 81, 31, 39, 99, 98], ⟨67, true, (100527/1000000)⟩⟩, ⟨.polynomial 53, [6, 17], ⟨124, true, (724219/1000000)⟩⟩, ⟨.polynomial 54, [103, 42, 11], ⟨34, true, (441383/1000000)⟩⟩, ⟨.polynomial 55, [104, 2, 18], ⟨37, true, (368861/1000000)⟩⟩, ⟨.polynomial 56, [105, 102, 21], ⟨38, true, (70653/200000)⟩⟩, ⟨.polynomial 57, [105, 11, 88], ⟨49, true, (395251/1000000)⟩⟩, ⟨.polynomial 58, [8, 40, 87], ⟨58, true, (454503/1000000)⟩⟩]
def state74 : List Endpoint := [⟨58, true, (454503/1000000)⟩, ⟨49, true, (395251/1000000)⟩, ⟨38, true, (70653/200000)⟩, ⟨37, true, (368861/1000000)⟩, ⟨34, true, (441383/1000000)⟩, ⟨124, true, (724219/1000000)⟩, ⟨67, true, (100527/1000000)⟩, ⟨247, true, (42059/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨58, true, (454503/1000000)⟩, ⟨49, true, (395251/1000000)⟩, ⟨38, true, (70653/200000)⟩, ⟨37, true, (368861/1000000)⟩, ⟨34, true, (441383/1000000)⟩, ⟨124, true, (724219/1000000)⟩, ⟨247, true, (42059/250000)⟩, ⟨237, true, (69601/500000)⟩, ⟨679, true, (183457/1000000)⟩, ⟨279, true, (227857/1000000)⟩, ⟨146, false, (56259/100000)⟩, ⟨356, true, (216293/1000000)⟩, ⟨579, true, (100303/1000000)⟩, ⟨246, false, (375339/1000000)⟩, ⟨378, true, (162463/1000000)⟩, ⟨467, true, (52697/500000)⟩, ⟨135, false, (170509/250000)⟩, ⟨134, false, (840549/1000000)⟩, ⟨158, true, (8419/25000)⟩, ⟨345, true, (79491/250000)⟩, ⟨129, true, (95019/250000)⟩, ⟨14, true, (17407/40000)⟩, ⟨157, true, (3769/25000)⟩, ⟨167, true, (25529/125000)⟩, ⟨145, true, (159451/1000000)⟩, ⟨256, true, (95263/1000000)⟩, ⟨248, true, (24253/200000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 14, 15, 18, 20, 21, 23, 25, 26, 27, 30, 31, 35, 38, 40, 42, 43, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 60, [6, 9, 48], ⟨249, true, (489093/1000000)⟩⟩, ⟨.polynomial 63, [55, 15, 47], ⟨358, true, (348463/1000000)⟩⟩, ⟨.polynomial 73, [53, 17, 25], ⟨146, true, (201313/500000)⟩⟩, ⟨.polynomial 65, [18, 51, 11], ⟨469, true, (381851/1000000)⟩⟩, ⟨.polynomial 0, [66, 30, 64, 9, 39], ⟨234, true, (124393/1000000)⟩⟩, ⟨.polynomial 1, [0, 25, 67, 4, 43], ⟨239, true, (210967/1000000)⟩⟩, ⟨.polynomial 2, [11, 64, 5, 65, 40], ⟨246, true, (49319/250000)⟩⟩, ⟨.polynomial 4, [74, 5, 9, 62, 48], ⟨138, true, (152601/500000)⟩⟩]
def state75 : List Endpoint := [⟨138, true, (152601/500000)⟩, ⟨246, true, (49319/250000)⟩, ⟨239, true, (210967/1000000)⟩, ⟨234, true, (124393/1000000)⟩, ⟨469, true, (381851/1000000)⟩, ⟨146, true, (201313/500000)⟩, ⟨358, true, (348463/1000000)⟩, ⟨249, true, (489093/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 5, [70, 6, 68, 63, 39], ⟨235, true, (204731/1000000)⟩⟩, ⟨.polynomial 7, [4, 59, 14, 65, 26], ⟨248, true, (60709/500000)⟩⟩, ⟨.polynomial 68, [15, 25, 3, 61, 20], ⟨247, true, (42071/250000)⟩⟩, ⟨.polynomial 8, [79, 57, 11, 65, 43], ⟨57, true, (88517/500000)⟩⟩, ⟨.polynomial 10, [31, 59, 67, 64, 41], ⟨359, true, (7011/50000)⟩⟩, ⟨.polynomial 13, [18, 60, 33, 37, 49], ⟨149, true, (154941/1000000)⟩⟩, ⟨.polynomial 76, [73, 10, 72, 11, 27], ⟨169, true, (97187/500000)⟩⟩, ⟨.polynomial 77, [14, 62, 35, 67, 43], ⟨259, true, (161693/1000000)⟩⟩]
def state76 : List Endpoint := [⟨259, true, (161693/1000000)⟩, ⟨169, true, (97187/500000)⟩, ⟨149, true, (154941/1000000)⟩, ⟨359, true, (7011/50000)⟩, ⟨57, true, (88517/500000)⟩, ⟨247, true, (42071/250000)⟩, ⟨248, true, (60709/500000)⟩, ⟨235, true, (204731/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 17, [70, 17, 28, 20, 3, 81, 56], ⟨379, true, (68167/500000)⟩⟩, ⟨.polynomial 18, [22, 80, 67, 86, 7, 81, 52], ⟨46, true, (6429/50000)⟩⟩, ⟨.polynomial 19, [73, 81, 36, 84, 16, 82, 49], ⟨56, true, (156187/1000000)⟩⟩, ⟨.polynomial 22, [1, 39, 15, 89, 20, 78, 57], ⟨69, true, (27819/200000)⟩⟩, ⟨.polynomial 69, [38, 81, 12, 45, 18, 79, 36], ⟨268, true, (136063/1000000)⟩⟩, ⟨.polynomial 23, [76, 79, 68, 82, 8, 80, 51], ⟨256, true, (2977/31250)⟩⟩, ⟨.polynomial 27, [19, 76, 37, 77, 73, 33, 55], ⟨167, true, (25541/125000)⟩⟩, ⟨.polynomial 29, [91, 72, 21, 88, 25, 76, 62], ⟨347, true, (66001/500000)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (66001/500000)⟩, ⟨167, true, (25541/125000)⟩, ⟨256, true, (2977/31250)⟩, ⟨268, true, (136063/1000000)⟩, ⟨69, true, (27819/200000)⟩, ⟨56, true, (156187/1000000)⟩, ⟨46, true, (6429/50000)⟩, ⟨379, true, (68167/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 30, [19, 46, 29, 78, 86, 77, 41], ⟨257, true, (133309/1000000)⟩⟩, ⟨.polynomial 82, [30, 37, 11, 0, 45, 78, 62], ⟨157, true, (9437/62500)⟩⟩, ⟨.polynomial 32, [21, 11, 83, 84, 88, 22, 64], ⟨369, true, (50203/250000)⟩⟩, ⟨.polynomial 42, [16, 36, 75], ⟨249, true, (489141/1000000)⟩⟩, ⟨.polynomial 44, [87, 86, 13], ⟨129, true, (190187/500000)⟩⟩, ⟨.polynomial 79, [80, 44, 6], ⟨146, true, (201361/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [74, 23, 12, 99, 32, 90, 86], ⟨368, true, (167411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 10, 94, 100, 96, 20, 80], ⟨467, true, (105419/1000000)⟩⟩]
def state78 : List Endpoint := [⟨467, true, (105419/1000000)⟩, ⟨368, true, (167411/1000000)⟩, ⟨146, true, (201361/500000)⟩, ⟨129, true, (190187/500000)⟩, ⟨249, true, (489141/1000000)⟩, ⟨369, true, (50203/250000)⟩, ⟨157, true, (9437/62500)⟩, ⟨257, true, (133309/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨467, true, (105419/1000000)⟩, ⟨368, true, (167411/1000000)⟩, ⟨146, true, (201361/500000)⟩, ⟨129, true, (190187/500000)⟩, ⟨249, true, (489141/1000000)⟩, ⟨369, true, (50203/250000)⟩, ⟨157, true, (9437/62500)⟩, ⟨347, true, (66001/500000)⟩, ⟨167, true, (25541/125000)⟩, ⟨256, true, (2977/31250)⟩, ⟨69, true, (27819/200000)⟩, ⟨56, true, (156187/1000000)⟩, ⟨46, true, (6429/50000)⟩, ⟨379, true, (68167/500000)⟩, ⟨259, true, (161693/1000000)⟩, ⟨169, true, (97187/500000)⟩, ⟨149, true, (154941/1000000)⟩, ⟨359, true, (7011/50000)⟩, ⟨57, true, (88517/500000)⟩, ⟨248, true, (60709/500000)⟩, ⟨235, true, (204731/1000000)⟩, ⟨246, true, (49319/250000)⟩, ⟨239, true, (210967/1000000)⟩, ⟨469, true, (381851/1000000)⟩, ⟨358, true, (348463/1000000)⟩, ⟨38, true, (70653/200000)⟩, ⟨37, true, (368861/1000000)⟩, ⟨124, true, (724219/1000000)⟩, ⟨237, true, (69601/500000)⟩, ⟨14, true, (17407/40000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 30, 34, 35, 37, 39, 53, 59, 60, 65, 66, 67, 70, 71, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [38, 52, 10, 62, 26, 28, 13], ⟨367, true, (175459/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [38, 48, 19, 60, 26, 51, 25], ⟨378, true, (162511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [37, 4, 55, 23, 37], ⟨246, false, (187599/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [38, 5, 56, 24, 17, 49, 44], ⟨569, true, (31191/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [37, 19, 56, 57, 31, 8], ⟨246, true, (197283/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [38, 20, 57, 58, 25, 54, 22], ⟨356, true, (43269/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [39, 21, 58, 59, 41, 22], ⟨146, false, (562517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [39, 54, 55, 14, 62, 2, 16], ⟨267, true, (56003/500000)⟩⟩]
def state79 : List Endpoint := [⟨267, true, (56003/500000)⟩, ⟨146, false, (562517/1000000)⟩, ⟨356, true, (43269/200000)⟩, ⟨246, true, (197283/1000000)⟩, ⟨569, true, (31191/250000)⟩, ⟨246, false, (187599/500000)⟩, ⟨378, true, (162511/1000000)⟩, ⟨367, true, (175459/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [40, 55, 56, 15, 30, 12, 22], ⟨279, true, (114151/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [41, 56, 57, 16, 14, 32, 5], ⟨679, true, (91833/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 18, 10, 55, 37, 5], ⟨247, true, (168339/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [41, 50, 51, 17, 22, 69, 68], ⟨67, true, (20107/200000)⟩⟩, ⟨.polynomial 53, [4, 12], ⟨124, true, (28971/40000)⟩⟩, ⟨.polynomial 80, [75, 25, 8], ⟨24, true, (418863/1000000)⟩⟩, ⟨.polynomial 55, [74, 2, 13], ⟨37, true, (184497/500000)⟩⟩, ⟨.polynomial 56, [75, 72, 16], ⟨38, true, (353411/1000000)⟩⟩]
def state80 : List Endpoint := [⟨38, true, (353411/1000000)⟩, ⟨37, true, (184497/500000)⟩, ⟨24, true, (418863/1000000)⟩, ⟨124, true, (28971/40000)⟩, ⟨67, true, (20107/200000)⟩, ⟨247, true, (168339/1000000)⟩, ⟨679, true, (91833/500000)⟩, ⟨279, true, (114151/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨38, true, (353411/1000000)⟩, ⟨37, true, (184497/500000)⟩, ⟨24, true, (418863/1000000)⟩, ⟨124, true, (28971/40000)⟩, ⟨247, true, (168339/1000000)⟩, ⟨679, true, (91833/500000)⟩, ⟨279, true, (114151/500000)⟩, ⟨356, true, (43269/200000)⟩, ⟨246, false, (187599/500000)⟩, ⟨378, true, (162511/1000000)⟩, ⟨467, true, (105419/1000000)⟩, ⟨129, true, (190187/500000)⟩, ⟨167, true, (25541/125000)⟩, ⟨248, true, (60709/500000)⟩, ⟨14, true, (17407/40000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 5, 6, 7, 10, 13, 14, 16, 19, 24, 35, 45, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 79] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 60, [4, 6, 23], ⟨249, true, (489641/1000000)⟩⟩, ⟨.polynomial 63, [30, 10, 22], ⟨358, true, (348511/1000000)⟩⟩, ⟨.polynomial 73, [28, 12, 14], ⟨146, true, (402747/1000000)⟩⟩, ⟨.polynomial 65, [13, 26, 8], ⟨469, true, (76417/200000)⟩⟩, ⟨.polynomial 0, [40, 17, 39, 7, 22], ⟨234, true, (31113/250000)⟩⟩, ⟨.polynomial 2, [8, 38, 4, 39, 22], ⟨246, true, (98687/500000)⟩⟩, ⟨.polynomial 81, [8, 31, 20, 19, 25], ⟨48, true, (48713/250000)⟩⟩, ⟨.polynomial 76, [41, 3, 40, 4, 15], ⟨169, true, (38907/200000)⟩⟩]
def state81 : List Endpoint := [⟨169, true, (38907/200000)⟩, ⟨48, true, (48713/250000)⟩, ⟨246, true, (98687/500000)⟩, ⟨234, true, (31113/250000)⟩, ⟨469, true, (76417/200000)⟩, ⟨146, true, (402747/1000000)⟩, ⟨358, true, (348511/1000000)⟩, ⟨249, true, (489641/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 77, [7, 30, 19, 35, 23], ⟨259, true, (161851/1000000)⟩⟩, ⟨.polynomial 27, [6, 38, 19, 39, 35, 16, 25], ⟨167, true, (204381/1000000)⟩⟩, ⟨.polynomial 29, [50, 34, 8, 48, 10, 38, 30], ⟨347, true, (16503/125000)⟩⟩, ⟨.polynomial 32, [6, 3, 43, 44, 47, 7, 30], ⟨369, true, (200923/1000000)⟩⟩, ⟨.polynomial 44, [46, 45, 4], ⟨129, true, (76107/200000)⟩⟩, ⟨.polynomial 45, [2, 42, 41], ⟨345, true, (39753/125000)⟩⟩, ⟨.polynomial 79, [40, 24, 4], ⟨146, true, (1007/2500)⟩⟩, ⟨.polynomial 52, [1], ⟨135, false, (85247/125000)⟩⟩]
def state82 : List Endpoint := [⟨135, false, (85247/125000)⟩, ⟨146, true, (1007/2500)⟩, ⟨345, true, (39753/125000)⟩, ⟨129, true, (76107/200000)⟩, ⟨369, true, (200923/1000000)⟩, ⟨347, true, (16503/125000)⟩, ⟨167, true, (204381/1000000)⟩, ⟨259, true, (161851/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [35, 1, 50, 10, 7, 43, 38], ⟨569, true, (124843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [33, 45, 46, 6, 5, 13, 0], ⟨679, true, (91889/500000)⟩⟩]
def state83 : List Endpoint := [⟨679, true, (91889/500000)⟩, ⟨569, true, (124843/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-353411/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-17407/40000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-76107/200000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-348511/1000000),[])]
def factor7 : Polynomial := [((85247/125000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((85247/125000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-91889/500000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-184497/500000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6]), (1,[1])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-48713/250000),[])]
def factor28 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-28971/40000),[])]
def factor29 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-279/1000),[])]
def factor30 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (353411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((353411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (17407/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((17407/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (76107/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((76107/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (348511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((348511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (39753/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((39753/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (85247/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((85247/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (91889/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((91889/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (184497/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((184497/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨48, true, (48713/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((48713/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (28971/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((28971/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((174939/1000000),(34361/100000)), ((260039/1000000),(2167/5000)), ((633017/1000000),(709729/1000000)), ((121113/200000),(183259/250000)), ((5883/10000),(688409/1000000)), ((717573/1000000),(155757/200000)), ((118107/500000),(1284/3125)), ((88701/500000),(175279/500000)), ((677669/1000000),(404931/500000)), ((31409/62500),(688853/1000000)), ((12001/12500),1), ((8337/25000),(455863/1000000)), ((22483/62500),(457367/1000000)), ((933389/1000000),1)]

def box0 : Box := [((34741/250000),(21839/50000)), ((6171/31250),(27337/50000)), ((273177/500000),(215611/250000)), ((92707/200000),(86671/100000)), ((231449/500000),(86671/100000)), ((574139/1000000),(174391/200000)), ((6171/31250),(233819/500000)), ((6841/40000),(468697/1000000)), ((25033/62500),(220/251)), ((374081/1000000),(777141/1000000)), ((75343/100000),1), ((95311/500000),(31657/55000)), ((128627/500000),(31657/55000)), ((2917/4000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(34741/250000)⟩, ⟨1,11,true,(95311/500000)⟩, ⟨2,0,false,(21839/50000)⟩, ⟨2,5,true,(574139/1000000)⟩, ⟨3,1,false,(27337/50000)⟩, ⟨4,12,true,(128627/500000)⟩, ⟨5,2,false,(215611/250000)⟩, ⟨5,10,true,(75343/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((34741/250000),(21839/50000)), ((6171/31250),(27337/50000)), ((273177/500000),(215611/250000)), ((92707/200000),(86671/100000)), ((95127/200000),(782573/1000000)), ((574139/1000000),(164593/200000)), ((6171/31250),(233819/500000)), ((6841/40000),(468697/1000000)), ((25033/62500),(215611/250000)), ((374081/1000000),(777141/1000000)), ((846829/1000000),1), ((95311/500000),(31657/55000)), ((128627/500000),(17631/31250)), ((83297/100000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(846829/1000000)⟩, ⟨7,4,false,(838937/1000000)⟩, ⟨8,4,false,(782573/1000000)⟩, ⟨9,4,true,(95127/200000)⟩, ⟨9,5,false,(164593/200000)⟩, ⟨9,12,false,(17631/31250)⟩, ⟨9,13,true,(83297/100000)⟩, ⟨10,8,false,(215611/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((34741/250000),(21839/50000)), ((6171/31250),(27337/50000)), ((273177/500000),(215611/250000)), ((92707/200000),(86671/100000)), ((95127/200000),(782573/1000000)), ((574139/1000000),(164593/200000)), ((53103/250000),(460873/1000000)), ((171447/1000000),(40869/100000)), ((585063/1000000),(215611/250000)), ((211339/500000),(767693/1000000)), ((846829/1000000),1), ((95311/500000),(31657/55000)), ((128627/500000),(17631/31250)), ((83297/100000),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(27113/62500)⟩, ⟨12,9,false,(767693/1000000)⟩, ⟨13,7,true,(171447/1000000)⟩, ⟨14,7,false,(40869/100000)⟩, ⟨15,6,true,(53103/250000)⟩, ⟨16,6,false,(460873/1000000)⟩, ⟨17,8,true,(585063/1000000)⟩, ⟨18,9,true,(211339/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((27971/200000),(21839/50000)), ((53103/250000),(104929/200000)), ((116337/200000),(13327/15625)), ((59041/125000),(782573/1000000)), ((95127/200000),(782573/1000000)), ((574139/1000000),(164593/200000)), ((53103/250000),(460873/1000000)), ((171447/1000000),(40869/100000)), ((585063/1000000),(215611/250000)), ((211339/500000),(767693/1000000)), ((846829/1000000),1), ((95311/500000),(31657/55000)), ((128627/500000),(17631/31250)), ((83297/100000),1)]
def cutGroup3 : List Cut := [⟨19,3,false,(164593/200000)⟩, ⟨20,0,true,(27971/200000)⟩, ⟨21,2,false,(13327/15625)⟩, ⟨22,1,true,(53103/250000)⟩, ⟨23,3,false,(782573/1000000)⟩, ⟨24,1,false,(104929/200000)⟩, ⟨24,3,true,(59041/125000)⟩, ⟨25,2,true,(116337/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((29039/200000),(38779/100000)), ((53103/250000),(51391/100000)), ((116337/200000),(13327/15625)), ((122077/250000),(782573/1000000)), ((95127/200000),(782573/1000000)), ((8283/12500),(164593/200000)), ((53103/250000),(460873/1000000)), ((171447/1000000),(40869/100000)), ((585063/1000000),(215611/250000)), ((451147/1000000),(767693/1000000)), ((846829/1000000),1), ((18341/62500),(31657/55000)), ((128627/500000),(17631/31250)), ((83297/100000),1)]
def cutGroup4 : List Cut := [⟨26,9,true,(451147/1000000)⟩, ⟨0,0,true,(29039/200000)⟩, ⟨1,11,true,(18341/62500)⟩, ⟨27,3,true,(122077/250000)⟩, ⟨2,0,false,(38779/100000)⟩, ⟨2,5,true,(58037/100000)⟩, ⟨3,1,false,(51391/100000)⟩, ⟨28,5,true,(8283/12500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((29039/200000),(38779/100000)), ((53103/250000),(51391/100000)), ((116337/200000),(404931/500000)), ((8059/15625),(782573/1000000)), ((95127/200000),(183259/250000)), ((8283/12500),(164593/200000)), ((53103/250000),(460873/1000000)), ((171447/1000000),(40869/100000)), ((585063/1000000),(215611/250000)), ((451147/1000000),(767693/1000000)), ((870781/1000000),1), ((18341/62500),(560253/1000000)), ((312631/1000000),(17631/31250)), ((83297/100000),1)]
def cutGroup5 : List Cut := [⟨4,12,true,(312631/1000000)⟩, ⟨5,2,false,(404931/500000)⟩, ⟨5,3,true,(8059/15625)⟩, ⟨5,10,true,(857387/1000000)⟩, ⟨5,11,false,(560253/1000000)⟩, ⟨6,10,true,(870781/1000000)⟩, ⟨7,4,false,(194033/250000)⟩, ⟨8,4,false,(183259/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((29039/200000),(38779/100000)), ((53103/250000),(51391/100000)), ((116337/200000),(404931/500000)), ((535281/1000000),(782573/1000000)), ((5883/10000),(183259/250000)), ((8283/12500),(155757/200000)), ((53103/250000),(460873/1000000)), ((171447/1000000),(40869/100000)), ((585063/1000000),(404931/500000)), ((451147/1000000),(688853/1000000)), ((870781/1000000),1), ((18341/62500),(508793/1000000)), ((312631/1000000),(457367/1000000)), ((933389/1000000),1)]
def cutGroup6 : List Cut := [⟨29,3,true,(535281/1000000)⟩, ⟨29,11,false,(508793/1000000)⟩, ⟨9,4,true,(5883/10000)⟩, ⟨9,5,false,(155757/200000)⟩, ⟨9,12,false,(457367/1000000)⟩, ⟨9,13,true,(933389/1000000)⟩, ⟨10,8,false,(404931/500000)⟩, ⟨12,9,false,(688853/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((29039/200000),(38779/100000)), ((260039/1000000),(51391/100000)), ((116337/200000),(404931/500000)), ((535281/1000000),(782573/1000000)), ((5883/10000),(183259/250000)), ((8283/12500),(155757/200000)), ((118107/500000),(1284/3125)), ((88701/500000),(175279/500000)), ((677669/1000000),(404931/500000)), ((31409/62500),(688853/1000000)), ((870781/1000000),1), ((18341/62500),(508793/1000000)), ((312631/1000000),(457367/1000000)), ((933389/1000000),1)]
def cutGroup7 : List Cut := [⟨13,7,true,(88701/500000)⟩, ⟨14,7,false,(175279/500000)⟩, ⟨15,6,true,(118107/500000)⟩, ⟨16,1,true,(260039/1000000)⟩, ⟨16,6,false,(1284/3125)⟩, ⟨17,8,true,(677669/1000000)⟩, ⟨18,9,true,(729/1600)⟩, ⟨30,9,true,(31409/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((33829/200000),(38779/100000)), ((260039/1000000),(246261/500000)), ((633017/1000000),(15833/20000)), ((535281/1000000),(183259/250000)), ((5883/10000),(183259/250000)), ((8283/12500),(155757/200000)), ((118107/500000),(1284/3125)), ((88701/500000),(175279/500000)), ((677669/1000000),(404931/500000)), ((31409/62500),(688853/1000000)), ((870781/1000000),1), ((18341/62500),(508793/1000000)), ((312631/1000000),(457367/1000000)), ((933389/1000000),1)]
def cutGroup8 : List Cut := [⟨19,3,false,(155757/200000)⟩, ⟨31,2,true,(5883/10000)⟩, ⟨20,0,true,(33829/200000)⟩, ⟨21,2,false,(404189/500000)⟩, ⟨23,3,false,(183259/250000)⟩, ⟨24,1,false,(246261/500000)⟩, ⟨25,2,true,(633017/1000000)⟩, ⟨32,2,false,(15833/20000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((174939/1000000),(34361/100000)), ((260039/1000000),(2167/5000)), ((633017/1000000),(383621/500000)), ((284581/500000),(183259/250000)), ((5883/10000),(183259/250000)), ((717573/1000000),(155757/200000)), ((118107/500000),(1284/3125)), ((88701/500000),(175279/500000)), ((677669/1000000),(404931/500000)), ((31409/62500),(688853/1000000)), ((870781/1000000),1), ((8337/25000),(508793/1000000)), ((22483/62500),(457367/1000000)), ((933389/1000000),1)]
def cutGroup9 : List Cut := [⟨0,0,true,(174939/1000000)⟩, ⟨1,11,true,(8337/25000)⟩, ⟨2,0,false,(34361/100000)⟩, ⟨3,1,false,(2167/5000)⟩, ⟨28,3,true,(284581/500000)⟩, ⟨28,5,true,(717573/1000000)⟩, ⟨4,12,true,(22483/62500)⟩, ⟨5,2,false,(383621/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨5,3,true,(586897/1000000)⟩, ⟨5,10,true,(463419/500000)⟩, ⟨5,11,false,(479619/1000000)⟩, ⟨6,2,false,(709729/1000000)⟩, ⟨6,4,false,(688409/1000000)⟩, ⟨6,10,true,(12001/12500)⟩, ⟨29,3,true,(121113/200000)⟩, ⟨29,11,false,(455863/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  exact coordinate_false p hbox hs hstate83


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmmpm
