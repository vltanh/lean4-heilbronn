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

/-! The scalar contradiction of the AB/EF route Rpppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmmm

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

def facts : List SFact := [Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (1,7,8) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (1,7,8) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,8) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 2, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 2, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩]) ht9 (by rfl)
  let tb22 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (5,6,2) true) :: tb17
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf22 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (0,4,7) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨149, false, (219961273/440000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨48, false, (697167/1000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (8584151379/25000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (219961273/440000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((219961273/440000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (139704242359/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((139704242359/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (51108008553/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((51108008553/125000000000))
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
    cap_seed hs (0,5,8) false (52937752401/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((52937752401/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (697167/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((697167/1000000))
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
    cap_seed hs (0,3,5) true (86671/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((86671/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (82442468053/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((82442468053/100000000000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (13047290001/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13047290001/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (739975193/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-739975193/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (1,[57, 458]), (-1,[58, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(-1,[345, 578]), (1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 4 5 7 8
def clause : Clause := [[(-1,[457, 138]), (-1,[578, 134]), (-1,[478, 135]), (1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 8 2 1 6 9
def clause : Clause := [[(-1,[126, 489]), (-1,[169, 248]), (-1,[269, 148]), (1,[129, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [[(1,[24, 568]), (-1,[248, 56]), (-1,[48, 256]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(-1,[124, 578]), (1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(-1,[134, 578]), (1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (-1,[479, 58]), (1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 5 8 2 4 7 9
def clause : Clause := [[(-1,[247, 589]), (-1,[479, 258]), (1,[279, 458]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 8 3 4 7 9
def clause : Clause := [[(-1,[347, 589]), (-1,[479, 358]), (1,[379, 458]), (-1,[349, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [[(-1,[467, 589]), (1,[679, 458]), (-1,[479, 568]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 9 0 2 4 8
def clause : Clause := [[(1,[24, 689]), (-1,[248, 69]), (-1,[48, 269]), (-1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := earSupportTerms (1,4,8,6,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [[(1,[357, 589]), (-1,[358, 579]), (-1,[359, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (-1,[46, 269]), (1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [[(-1,[347, 578]), (1,[357, 478]), (-1,[378, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(1,[357, 789]), (-1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 6 4 1 8 9
def clause : Clause := [[(-1,[148, 269]), (1,[189, 246]), (-1,[489, 126]), (-1,[149, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(1,[257, 148]), (-1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 4 9 3 5 7 8
def clause : Clause := [[(1,[357, 489]), (-1,[578, 349]), (-1,[378, 459]), (-1,[358, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 5 7 0 3 4 8
def clause : Clause := [[(-1,[34, 578]), (-1,[348, 57]), (1,[48, 357]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 7 2 3 4 8
def clause : Clause := [[(-1,[234, 578]), (-1,[348, 257]), (1,[248, 357]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 9 2 4 1 8
def clause : Clause := [[(1,[124, 689]), (-1,[148, 269]), (-1,[128, 469]), (-1,[248, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C126

namespace C127
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C127

namespace C128
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(1,[257, 178]), (-1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(1,[357, 178]), (-1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [[(1,[135, 267]), (-1,[157, 236]), (-1,[137, 256]), (-1,[357, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [[(1,[137, 268]), (-1,[178, 236]), (-1,[378, 126]), (-1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(-1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 6 5 1 7 9
def clause : Clause := [[(-1,[157, 269]), (1,[179, 256]), (-1,[579, 126]), (-1,[159, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 5 2 1 7 9
def clause : Clause := [[(-1,[127, 359]), (-1,[179, 235]), (1,[279, 135]), (-1,[129, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 1 2 7 8 9
def clause : Clause := [[(-1,[278, 139]), (-1,[789, 123]), (1,[289, 137]), (-1,[279, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 7 9 0 4 1 8
def clause : Clause := [[(-1,[14, 789]), (1,[148, 79]), (-1,[18, 479]), (-1,[48, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 4 8 6 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,6) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C126.terms (by
      have h := p.upper_area.1
      norm_num [C126.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C127.terms (by
      have h := p.upper_area.2
      norm_num [C127.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 53, 50], ⟨169, false, (385981/1000000)⟩⟩, ⟨.polynomial 1, [77, 65, 76, 66, 25], ⟨89, true, (150417/1000000)⟩⟩, ⟨.polynomial 2, [80, 58, 78, 59, 26], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 3, [63, 59, 61, 60, 13], ⟨234, true, (111243/1000000)⟩⟩, ⟨.polynomial 4, [0, 56, 64, 59, 17], ⟨239, true, (62507/500000)⟩⟩, ⟨.polynomial 5, [62, 55, 60, 58, 14], ⟨246, true, (158203/1000000)⟩⟩, ⟨.polynomial 6, [80, 53, 77, 55, 27], ⟨358, true, (150877/1000000)⟩⟩, ⟨.polynomial 7, [80, 0, 78, 52, 27], ⟨138, true, (100509/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (100509/500000)⟩, ⟨358, true, (150877/1000000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨239, true, (62507/500000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨128, true, (9161/31250)⟩, ⟨89, true, (150417/1000000)⟩, ⟨169, false, (385981/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 53, 68, 57, 15], ⟨235, true, (18773/125000)⟩⟩, ⟨.polynomial 9, [88, 45, 75, 66, 26], ⟨247, true, (123413/1000000)⟩⟩, ⟨.polynomial 10, [6, 45, 67, 57, 17], ⟨248, true, (4399/40000)⟩⟩, ⟨.polynomial 11, [68, 49, 0, 52, 12], ⟨245, true, (59547/200000)⟩⟩, ⟨.polynomial 11, [69, 50, 1, 53, 26], ⟨148, true, (306073/1000000)⟩⟩, ⟨.polynomial 12, [70, 42, 2, 47, 14], ⟨249, true, (72959/250000)⟩⟩, ⟨.polynomial 13, [88, 52, 83, 7, 22], ⟨58, true, (69103/200000)⟩⟩, ⟨.polynomial 14, [84, 42, 0, 54, 17], ⟨57, true, (142051/1000000)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (142051/1000000)⟩, ⟨58, true, (69103/200000)⟩, ⟨249, true, (72959/250000)⟩, ⟨148, true, (306073/1000000)⟩, ⟨245, true, (59547/200000)⟩, ⟨248, true, (4399/40000)⟩, ⟨247, true, (123413/1000000)⟩, ⟨235, true, (18773/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [4, 44, 70, 53, 19], ⟨259, true, (113569/1000000)⟩⟩, ⟨.polynomial 16, [62, 56, 61, 58, 25], ⟨157, true, (21361/200000)⟩⟩, ⟨.polynomial 17, [63, 56, 11, 59, 26], ⟨158, true, (144317/500000)⟩⟩, ⟨.polynomial 18, [68, 47, 64, 56, 22], ⟨359, true, (66659/500000)⟩⟩, ⟨.polynomial 19, [69, 47, 13, 59, 22], ⟨357, true, (97779/1000000)⟩⟩, ⟨.polynomial 20, [59, 49, 58, 2, 24], ⟨589, true, (20111/200000)⟩⟩, ⟨.polynomial 21, [79, 50, 74, 63, 33], ⟨149, true, (122233/1000000)⟩⟩, ⟨.polynomial 22, [20, 0, 75, 10, 36], ⟨189, true, (69597/500000)⟩⟩]
def state2 : List Endpoint := [⟨189, true, (69597/500000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨589, true, (20111/200000)⟩, ⟨357, true, (97779/1000000)⟩, ⟨359, true, (66659/500000)⟩, ⟨158, true, (144317/500000)⟩, ⟨157, true, (21361/200000)⟩, ⟨259, true, (113569/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [95, 62, 9, 71, 30], ⟨48, true, (21921/100000)⟩⟩, ⟨.polynomial 23, [96, 63, 10, 72, 41], ⟨358, true, (157743/1000000)⟩⟩, ⟨.polynomial 24, [97, 55, 24, 73, 42], ⟨389, true, (65859/500000)⟩⟩, ⟨.polynomial 25, [16, 97, 56, 107, 13, 98, 48], ⟨289, true, (41863/250000)⟩⟩, ⟨.polynomial 26, [81, 92, 78, 96, 80, 95, 52], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 27, [86, 90, 16, 106, 18, 91, 39], ⟨46, true, (1983/15625)⟩⟩, ⟨.polynomial 28, [75, 91, 11, 102, 4, 92, 35], ⟨56, true, (61997/500000)⟩⟩, ⟨.polynomial 29, [78, 109, 6, 91, 102, 88, 52], ⟨128, true, (319537/1000000)⟩⟩]
def state3 : List Endpoint := [⟨128, true, (319537/1000000)⟩, ⟨56, true, (61997/500000)⟩, ⟨46, true, (1983/15625)⟩, ⟨169, true, (112813/1000000)⟩, ⟨289, true, (41863/250000)⟩, ⟨389, true, (65859/500000)⟩, ⟨358, true, (157743/1000000)⟩, ⟨48, true, (21921/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [2, 84, 64, 110, 96, 85, 45], ⟨69, true, (100241/1000000)⟩⟩, ⟨.polynomial 31, [78, 83, 61, 92, 13, 86, 37], ⟨256, true, (47167/500000)⟩⟩, ⟨.polynomial 32, [106, 6, 95, 29, 105, 84, 56], ⟨368, true, (94413/1000000)⟩⟩, ⟨.polynomial 33, [88, 81, 6, 31, 85, 83, 44], ⟨346, true, (72269/500000)⟩⟩, ⟨.polynomial 34, [104, 15, 72, 110, 102, 81, 44], ⟨17, true, (7003/31250)⟩⟩, ⟨.polynomial 35, [76, 29, 64, 85, 68, 82, 39], ⟨137, true, (261491/1000000)⟩⟩, ⟨.polynomial 36, [112, 69, 12, 104, 109, 77, 53], ⟨347, true, (102907/1000000)⟩⟩, ⟨.polynomial 37, [92, 68, 10, 28, 89, 26, 48], ⟨468, true, (116819/1000000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (116819/1000000)⟩, ⟨347, true, (102907/1000000)⟩, ⟨137, true, (261491/1000000)⟩, ⟨17, true, (7003/31250)⟩, ⟨346, true, (72269/500000)⟩, ⟨368, true, (94413/1000000)⟩, ⟨256, true, (47167/500000)⟩, ⟨69, true, (100241/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [29, 9, 15, 6, 116, 80, 64], ⟨568, true, (32509/200000)⟩⟩, ⟨.polynomial 39, [98, 68, 9, 80, 30, 23, 42], ⟨257, true, (37939/250000)⟩⟩, ⟨.polynomial 40, [99, 68, 19, 0, 94, 81, 54], ⟨157, true, (127981/1000000)⟩⟩, ⟨.polynomial 41, [91, 70, 35, 82, 90, 0, 44], ⟨357, true, (21409/200000)⟩⟩, ⟨.polynomial 42, [110, 22, 74, 29, 108, 71, 46], ⟨79, true, (41231/250000)⟩⟩, ⟨.polynomial 43, [41, 26, 102, 19, 105, 83, 52], ⟨258, true, (126237/500000)⟩⟩, ⟨.polynomial 44, [36, 24, 76, 0, 32, 73, 48], ⟨279, true, (1927/12500)⟩⟩, ⟨.polynomial 45, [8, 25, 77, 21, 93, 74, 49], ⟨379, true, (2493/20000)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (2493/20000)⟩, ⟨279, true, (1927/12500)⟩, ⟨258, true, (126237/500000)⟩, ⟨79, true, (41231/250000)⟩, ⟨357, true, (21409/200000)⟩, ⟨157, true, (127981/1000000)⟩, ⟨257, true, (37939/250000)⟩, ⟨568, true, (32509/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨379, true, (2493/20000)⟩, ⟨279, true, (1927/12500)⟩, ⟨79, true, (41231/250000)⟩, ⟨357, true, (21409/200000)⟩, ⟨157, true, (127981/1000000)⟩, ⟨257, true, (37939/250000)⟩, ⟨568, true, (32509/200000)⟩, ⟨468, true, (116819/1000000)⟩, ⟨347, true, (102907/1000000)⟩, ⟨137, true, (261491/1000000)⟩, ⟨17, true, (7003/31250)⟩, ⟨346, true, (72269/500000)⟩, ⟨368, true, (94413/1000000)⟩, ⟨256, true, (47167/500000)⟩, ⟨69, true, (100241/1000000)⟩, ⟨46, true, (1983/15625)⟩, ⟨169, true, (112813/1000000)⟩, ⟨389, true, (65859/500000)⟩, ⟨48, true, (21921/100000)⟩, ⟨189, true, (69597/500000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨589, true, (20111/200000)⟩, ⟨359, true, (66659/500000)⟩, ⟨158, true, (144317/500000)⟩, ⟨259, true, (113569/1000000)⟩, ⟨57, true, (142051/1000000)⟩, ⟨58, true, (69103/200000)⟩, ⟨248, true, (4399/40000)⟩, ⟨247, true, (123413/1000000)⟩, ⟨235, true, (18773/125000)⟩, ⟨138, true, (100509/500000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 23, 24, 25, 26, 28, 29, 31, 32, 33, 37, 38, 39, 40, 42, 44, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 84, 85, 87, 89, 90, 91, 93, 95, 96, 98, 99, 101, 105, 106, 107, 108, 109, 111, 114, 116, 120, 122, 124, 125, 126] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [60, 21, 57, 6, 59, 54, 36], ⟨679, true, (24661/200000)⟩⟩, ⟨.polynomial 47, [74, 78, 81, 72, 86, 8, 53], ⟨168, true, (18361/125000)⟩⟩, ⟨.polynomial 48, [29, 16, 20, 72, 85, 61, 54], ⟨689, true, (31667/200000)⟩⟩, ⟨.polynomial 49, [35, 19, 72, 73, 79, 62, 48], ⟨369, true, (154511/1000000)⟩⟩, ⟨.polynomial 50, [68, 69, 71, 62, 73, 58, 44], ⟨178, true, (95397/500000)⟩⟩, ⟨.polynomial 51, [37, 24, 78, 22, 81, 61, 44], ⟨289, true, (53141/250000)⟩⟩, ⟨.polynomial 52, [87, 21, 17], ⟨34, true, (7289/20000)⟩⟩, ⟨.polynomial 53, [88, 84, 19], ⟨38, true, (280413/1000000)⟩⟩]
def state6 : List Endpoint := [⟨38, true, (280413/1000000)⟩, ⟨34, true, (7289/20000)⟩, ⟨289, true, (53141/250000)⟩, ⟨178, true, (95397/500000)⟩, ⟨369, true, (154511/1000000)⟩, ⟨689, true, (31667/200000)⟩, ⟨168, true, (18361/125000)⟩, ⟨679, true, (24661/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [89, 22, 4], ⟨39, true, (43469/125000)⟩⟩, ⟨.polynomial 55, [88, 34, 72], ⟨45, true, (328051/1000000)⟩⟩, ⟨.polynomial 56, [89, 20, 71], ⟨14, true, (25631/62500)⟩⟩, ⟨.polynomial 57, [90, 13, 68], ⟨49, true, (87731/250000)⟩⟩, ⟨.polynomial 58, [40, 13, 69], ⟨249, true, (370573/1000000)⟩⟩, ⟨.polynomial 59, [85, 84, 11], ⟨128, true, (41611/125000)⟩⟩, ⟨.polynomial 60, [86, 84, 30], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 61, [23, 15, 72], ⟨349, true, (320557/1000000)⟩⟩]
def state7 : List Endpoint := [⟨349, true, (320557/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨128, true, (41611/125000)⟩, ⟨249, true, (370573/1000000)⟩, ⟨49, true, (87731/250000)⟩, ⟨14, true, (25631/62500)⟩, ⟨45, true, (328051/1000000)⟩, ⟨39, true, (43469/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [77, 74, 11], ⟨148, true, (188397/500000)⟩⟩, ⟨.polynomial 63, [77, 74, 16], ⟨469, true, (61861/200000)⟩⟩, ⟨.polynomial 64, [7, 65], ⟨15, true, (133491/1000000)⟩⟩, ⟨.polynomial 65, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 66, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 52, 36, 105, 13, 95, 89], ⟨368, true, (135969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 93, 99, 106, 11, 95, 5], ⟨146, true, (217307/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 94, 100, 107, 102, 51, 81], ⟨467, true, (98017/1000000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (98017/1000000)⟩, ⟨146, true, (217307/500000)⟩, ⟨368, true, (135969/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (133491/1000000)⟩, ⟨469, true, (61861/200000)⟩, ⟨148, true, (188397/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [74, 94, 38, 108, 3, 4], ⟨16, false, (103931/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 95, 39, 109, 107, 54, 47], ⟨356, true, (24623/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [74, 4, 103, 107, 108, 52], ⟨56, true, (68763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [75, 5, 104, 108, 76, 95], ⟨346, false, (67659/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [76, 6, 105, 109, 9, 95, 51], ⟨156, true, (42799/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [75, 90, 39, 108, 112, 56, 15], ⟨278, true, (159687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [76, 91, 40, 109, 23, 99], ⟨347, true, (4259/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [77, 92, 41, 110, 23, 99, 61], ⟨378, true, (130471/1000000)⟩⟩]
def state9 : List Endpoint := [⟨378, true, (130471/1000000)⟩, ⟨347, true, (4259/40000)⟩, ⟨278, true, (159687/1000000)⟩, ⟨156, true, (42799/200000)⟩, ⟨346, false, (67659/125000)⟩, ⟨56, true, (68763/500000)⟩, ⟨356, true, (24623/125000)⟩, ⟨16, false, (103931/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨378, true, (130471/1000000)⟩, ⟨347, true, (4259/40000)⟩, ⟨278, true, (159687/1000000)⟩, ⟨156, true, (42799/200000)⟩, ⟨346, false, (67659/125000)⟩, ⟨56, true, (68763/500000)⟩, ⟨356, true, (24623/125000)⟩, ⟨16, false, (103931/500000)⟩, ⟨467, true, (98017/1000000)⟩, ⟨146, true, (217307/500000)⟩, ⟨368, true, (135969/1000000)⟩, ⟨469, true, (61861/200000)⟩, ⟨148, true, (188397/500000)⟩, ⟨349, true, (320557/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨249, true, (370573/1000000)⟩, ⟨49, true, (87731/250000)⟩, ⟨14, true, (25631/62500)⟩, ⟨45, true, (328051/1000000)⟩, ⟨39, true, (43469/125000)⟩, ⟨289, true, (53141/250000)⟩, ⟨178, true, (95397/500000)⟩, ⟨689, true, (31667/200000)⟩, ⟨168, true, (18361/125000)⟩, ⟨357, true, (21409/200000)⟩, ⟨157, true, (127981/1000000)⟩, ⟨257, true, (37939/250000)⟩, ⟨137, true, (261491/1000000)⟩, ⟨256, true, (47167/500000)⟩, ⟨46, true, (1983/15625)⟩, ⟨389, true, (65859/500000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨359, true, (66659/500000)⟩, ⟨259, true, (113569/1000000)⟩, ⟨248, true, (4399/40000)⟩, ⟨138, true, (100509/500000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 19, 20, 21, 22, 23, 26, 27, 29, 30, 35, 36, 37, 41, 45, 47, 49, 52, 54, 56, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 116, 117] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [50, 9, 70, 36, 50], ⟨246, false, (171653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [51, 10, 71, 37, 51], ⟨126, false, (278103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 11, 72, 38, 35, 64, 59], ⟨569, true, (3227/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [53, 12, 73, 39, 17, 34], ⟨169, true, (20271/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [50, 0, 72, 74, 58, 21, 20], ⟨46, false, (170943/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [51, 1, 73, 75, 76, 20], ⟨246, true, (43273/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [52, 2, 74, 76, 43, 73, 19], ⟨346, true, (102211/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [53, 3, 75, 77, 57, 38], ⟨146, false, (113567/200000)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (113567/200000)⟩, ⟨346, true, (102211/500000)⟩, ⟨246, true, (43273/250000)⟩, ⟨46, false, (170943/500000)⟩, ⟨169, true, (20271/125000)⟩, ⟨569, true, (3227/31250)⟩, ⟨126, false, (278103/1000000)⟩, ⟨246, false, (171653/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [54, 4, 76, 78, 42, 20, 66], ⟨468, true, (4521/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [54, 72, 33, 10, 88, 27], ⟨57, true, (77629/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [55, 73, 34, 11, 29, 26, 86], ⟨79, true, (38107/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 72, 38, 12, 43, 73, 68], ⟨579, true, (48657/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [53, 68, 72, 75, 41, 17, 87], ⟨67, true, (110841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [54, 69, 73, 76, 7, 41, 82], ⟨267, true, (111521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [55, 70, 74, 77, 29, 47, 34], ⟨279, true, (12159/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [56, 71, 75, 78, 60, 81], ⟨347, false, (66387/250000)⟩⟩]
def state11 : List Endpoint := [⟨347, false, (66387/250000)⟩, ⟨279, true, (12159/62500)⟩, ⟨267, true, (111521/1000000)⟩, ⟨67, true, (110841/1000000)⟩, ⟨579, true, (48657/500000)⟩, ⟨79, true, (38107/200000)⟩, ⟨57, true, (77629/500000)⟩, ⟨468, true, (4521/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [57, 72, 76, 79, 83, 81, 51], ⟨137, true, (162669/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [58, 73, 77, 80, 10, 23, 27], ⟨367, true, (165417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [59, 74, 78, 81, 31, 50, 48], ⟨379, true, (35007/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [60, 75, 79, 82, 28, 22, 42], ⟨167, true, (113799/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [61, 76, 80, 83, 31, 17, 42], ⟨679, true, (5083/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [13, 1, 29, 82, 92, 15], ⟨247, true, (9259/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [14, 2, 30, 83, 72, 20], ⟨127, false, (311747/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [15, 3, 31, 84, 72, 37, 91], ⟨279, false, (498571/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, false, (498571/1000000)⟩, ⟨127, false, (311747/500000)⟩, ⟨247, true, (9259/62500)⟩, ⟨679, true, (5083/31250)⟩, ⟨167, true, (113799/500000)⟩, ⟨379, true, (35007/200000)⟩, ⟨367, true, (165417/1000000)⟩, ⟨137, true, (162669/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [16, 4, 32, 85, 91, 17], ⟨347, true, (4619/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [17, 5, 33, 86, 70, 90, 31], ⟨357, false, (29379/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,8, true⟩, [18, 6, 34, 87, 38, 17], ⟨478, true, (47329/500000)⟩⟩, ⟨.polynomial 67, [106, 78], ⟨58, true, (43211/125000)⟩⟩, ⟨.polynomial 68, [20, 35], ⟨14, false, (338429/500000)⟩⟩, ⟨.polynomial 69, [41, 79], ⟨248, true, (61253/500000)⟩⟩, ⟨.polynomial 70, [16, 38], ⟨124, true, (179097/250000)⟩⟩, ⟨.polynomial 71, [109, 60, 24], ⟨34, true, (212167/500000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (212167/500000)⟩, ⟨124, true, (179097/250000)⟩, ⟨248, true, (61253/500000)⟩, ⟨14, false, (338429/500000)⟩, ⟨58, true, (43211/125000)⟩, ⟨478, true, (47329/500000)⟩, ⟨357, false, (29379/125000)⟩, ⟨347, true, (4619/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨34, true, (212167/500000)⟩, ⟨124, true, (179097/250000)⟩, ⟨248, true, (61253/500000)⟩, ⟨14, false, (338429/500000)⟩, ⟨58, true, (43211/125000)⟩, ⟨478, true, (47329/500000)⟩, ⟨357, false, (29379/125000)⟩, ⟨347, true, (4619/40000)⟩, ⟨279, false, (498571/1000000)⟩, ⟨127, false, (311747/500000)⟩, ⟨247, true, (9259/62500)⟩, ⟨679, true, (5083/31250)⟩, ⟨167, true, (113799/500000)⟩, ⟨379, true, (35007/200000)⟩, ⟨367, true, (165417/1000000)⟩, ⟨137, true, (162669/500000)⟩, ⟨347, false, (66387/250000)⟩, ⟨279, true, (12159/62500)⟩, ⟨267, true, (111521/1000000)⟩, ⟨67, true, (110841/1000000)⟩, ⟨579, true, (48657/500000)⟩, ⟨79, true, (38107/200000)⟩, ⟨57, true, (77629/500000)⟩, ⟨146, false, (113567/200000)⟩, ⟨46, false, (170943/500000)⟩, ⟨169, true, (20271/125000)⟩, ⟨246, false, (171653/500000)⟩, ⟨378, true, (130471/1000000)⟩, ⟨278, true, (159687/1000000)⟩, ⟨156, true, (42799/200000)⟩, ⟨346, false, (67659/125000)⟩, ⟨16, false, (103931/500000)⟩, ⟨467, true, (98017/1000000)⟩, ⟨146, true, (217307/500000)⟩, ⟨368, true, (135969/1000000)⟩, ⟨14, true, (25631/62500)⟩, ⟨178, true, (95397/500000)⟩, ⟨357, true, (21409/200000)⟩, ⟨157, true, (127981/1000000)⟩, ⟨257, true, (37939/250000)⟩, ⟨256, true, (47167/500000)⟩, ⟨46, true, (1983/15625)⟩, ⟨149, true, (122233/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 31, 32, 34, 35, 36, 39, 40, 41, 42, 49, 53, 56, 57, 58, 60, 61, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 100, 102, 104, 105, 106, 107, 109, 110, 111, 112, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [78, 19, 14], ⟨37, true, (184629/500000)⟩⟩, ⟨.polynomial 73, [79, 77, 35], ⟨38, true, (321969/1000000)⟩⟩, ⟨.polynomial 74, [79, 24, 69], ⟨45, true, (170629/500000)⟩⟩, ⟨.polynomial 75, [80, 24, 67], ⟨49, true, (75307/200000)⟩⟩, ⟨.polynomial 76, [14, 43, 71], ⟨245, true, (3929/10000)⟩⟩, ⟨.polynomial 77, [15, 22, 69], ⟨249, true, (54461/125000)⟩⟩, ⟨.polynomial 78, [46, 78, 35], ⟨125, true, (401329/1000000)⟩⟩, ⟨.polynomial 79, [79, 25, 19], ⟨127, true, (432119/1000000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (432119/1000000)⟩, ⟨125, true, (401329/1000000)⟩, ⟨249, true, (54461/125000)⟩, ⟨245, true, (3929/10000)⟩, ⟨49, true, (75307/200000)⟩, ⟨45, true, (170629/500000)⟩, ⟨38, true, (321969/1000000)⟩, ⟨37, true, (184629/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 0, [80, 79, 33], ⟨129, true, (43521/125000)⟩⟩, ⟨.polynomial 80, [16, 46, 76], ⟨345, true, (986/3125)⟩⟩, ⟨.polynomial 81, [17, 25, 75], ⟨134, true, (533813/1000000)⟩⟩, ⟨.polynomial 82, [18, 24, 75], ⟨349, true, (38351/100000)⟩⟩, ⟨.polynomial 83, [79, 17, 74], ⟨458, true, (140329/500000)⟩⟩, ⟨.polynomial 84, [78, 18, 49], ⟨148, true, (94613/250000)⟩⟩, ⟨.polynomial 85, [46, 78, 25], ⟨469, true, (353673/1000000)⟩⟩, ⟨.polynomial 86, [20, 79, 76], ⟨489, true, (140329/500000)⟩⟩]
def state15 : List Endpoint := [⟨489, true, (140329/500000)⟩, ⟨469, true, (353673/1000000)⟩, ⟨148, true, (94613/250000)⟩, ⟨458, true, (140329/500000)⟩, ⟨349, true, (38351/100000)⟩, ⟨134, true, (533813/1000000)⟩, ⟨345, true, (986/3125)⟩, ⟨129, true, (43521/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 87, [95, 92, 94, 20, 73], ⟨56, true, (68777/500000)⟩⟩, ⟨.polynomial 88, [60, 10, 92, 12, 73], ⟨235, true, (177127/1000000)⟩⟩, ⟨.polynomial 3, [93, 20, 91, 19, 71], ⟨234, true, (123923/1000000)⟩⟩, ⟨.polynomial 5, [20, 90, 13, 91, 71], ⟨246, true, (187319/1000000)⟩⟩, ⟨.polynomial 6, [99, 90, 18, 10, 78], ⟨358, true, (179681/1000000)⟩⟩, ⟨.polynomial 89, [21, 8, 18, 91, 72], ⟨48, true, (7169/25000)⟩⟩, ⟨.polynomial 90, [22, 87, 99, 11, 25], ⟨347, true, (2057/15625)⟩⟩, ⟨.polynomial 91, [4, 10, 18, 93, 74], ⟨248, true, (67797/500000)⟩⟩]
def state16 : List Endpoint := [⟨248, true, (67797/500000)⟩, ⟨347, true, (2057/15625)⟩, ⟨48, true, (7169/25000)⟩, ⟨358, true, (179681/1000000)⟩, ⟨246, true, (187319/1000000)⟩, ⟨234, true, (123923/1000000)⟩, ⟨235, true, (177127/1000000)⟩, ⟨56, true, (68777/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [19, 66, 25, 90, 79], ⟨145, true, (134567/1000000)⟩⟩, ⟨.polynomial 93, [26, 57, 5, 90, 48], ⟨247, true, (77169/500000)⟩⟩, ⟨.polynomial 13, [105, 13, 23, 5, 77], ⟨58, true, (383639/1000000)⟩⟩, ⟨.polynomial 17, [96, 14, 6, 2, 78], ⟨158, true, (29867/100000)⟩⟩, ⟨.polynomial 18, [18, 91, 97, 94, 76], ⟨359, true, (34947/250000)⟩⟩, ⟨.polynomial 19, [19, 91, 8, 96, 76], ⟨357, true, (56319/500000)⟩⟩, ⟨.polynomial 94, [9, 50, 1, 92, 36], ⟨589, true, (32427/250000)⟩⟩, ⟨.polynomial 95, [24, 64, 103, 6, 87], ⟨156, true, (53661/250000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (53661/250000)⟩, ⟨589, true, (32427/250000)⟩, ⟨357, true, (56319/500000)⟩, ⟨359, true, (34947/250000)⟩, ⟨158, true, (29867/100000)⟩, ⟨58, true, (383639/1000000)⟩, ⟨247, true, (77169/500000)⟩, ⟨145, true, (134567/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [33, 95, 23, 7, 86], ⟨149, true, (2147/15625)⟩⟩, ⟨.polynomial 96, [113, 18, 74, 104, 59], ⟨69, true, (32547/250000)⟩⟩, ⟨.polynomial 97, [112, 67, 75, 102, 64], ⟨16, true, (96479/1000000)⟩⟩, ⟨.polynomial 97, [113, 68, 76, 103, 66], ⟨346, true, (251233/1000000)⟩⟩, ⟨.polynomial 98, [108, 21, 107, 69, 80], ⟨246, true, (189933/1000000)⟩⟩, ⟨.polynomial 98, [109, 22, 108, 70, 63], ⟨169, true, (213543/1000000)⟩⟩, ⟨.polynomial 99, [15, 100, 65, 105, 44], ⟨478, true, (51859/500000)⟩⟩, ⟨.polynomial 100, [66, 59, 52, 101, 45], ⟨789, true, (1541/12500)⟩⟩]
def state18 : List Endpoint := [⟨789, true, (1541/12500)⟩, ⟨478, true, (51859/500000)⟩, ⟨169, true, (213543/1000000)⟩, ⟨246, true, (189933/1000000)⟩, ⟨346, true, (251233/1000000)⟩, ⟨16, true, (96479/1000000)⟩, ⟨69, true, (32547/250000)⟩, ⟨149, true, (2147/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨789, true, (1541/12500)⟩, ⟨478, true, (51859/500000)⟩, ⟨169, true, (213543/1000000)⟩, ⟨246, true, (189933/1000000)⟩, ⟨346, true, (251233/1000000)⟩, ⟨16, true, (96479/1000000)⟩, ⟨69, true, (32547/250000)⟩, ⟨149, true, (2147/15625)⟩, ⟨156, true, (53661/250000)⟩, ⟨589, true, (32427/250000)⟩, ⟨357, true, (56319/500000)⟩, ⟨359, true, (34947/250000)⟩, ⟨158, true, (29867/100000)⟩, ⟨58, true, (383639/1000000)⟩, ⟨247, true, (77169/500000)⟩, ⟨248, true, (67797/500000)⟩, ⟨347, true, (2057/15625)⟩, ⟨48, true, (7169/25000)⟩, ⟨234, true, (123923/1000000)⟩, ⟨235, true, (177127/1000000)⟩, ⟨56, true, (68777/500000)⟩, ⟨489, true, (140329/500000)⟩, ⟨469, true, (353673/1000000)⟩, ⟨148, true, (94613/250000)⟩, ⟨458, true, (140329/500000)⟩, ⟨349, true, (38351/100000)⟩, ⟨134, true, (533813/1000000)⟩, ⟨345, true, (986/3125)⟩, ⟨129, true, (43521/125000)⟩, ⟨127, true, (432119/1000000)⟩, ⟨249, true, (54461/125000)⟩, ⟨245, true, (3929/10000)⟩, ⟨49, true, (75307/200000)⟩, ⟨38, true, (321969/1000000)⟩, ⟨37, true, (184629/500000)⟩, ⟨34, true, (212167/500000)⟩, ⟨124, true, (179097/250000)⟩, ⟨357, false, (29379/125000)⟩, ⟨279, false, (498571/1000000)⟩, ⟨127, false, (311747/500000)⟩, ⟨379, true, (35007/200000)⟩, ⟨137, true, (162669/500000)⟩, ⟨347, false, (66387/250000)⟩, ⟨579, true, (48657/500000)⟩, ⟨146, false, (113567/200000)⟩, ⟨46, false, (170943/500000)⟩, ⟨246, false, (171653/500000)⟩, ⟨378, true, (130471/1000000)⟩, ⟨278, true, (159687/1000000)⟩, ⟨346, false, (67659/125000)⟩, ⟨16, false, (103931/500000)⟩, ⟨146, true, (217307/500000)⟩, ⟨14, true, (25631/62500)⟩, ⟨157, true, (127981/1000000)⟩, ⟨257, true, (37939/250000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40, 41, 46, 48, 49, 53, 55, 56, 60, 63, 64, 66, 67, 68, 70, 71, 73, 75, 78, 79, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [30, 70, 28, 73, 56], ⟨259, true, (72911/500000)⟩⟩, ⟨.polynomial 27, [37, 84, 24, 88, 16, 6, 64], ⟨46, true, (17657/125000)⟩⟩, ⟨.polynomial 102, [29, 85, 26, 87, 79, 22, 47], ⟨358, true, (19959/100000)⟩⟩, ⟨.polynomial 103, [29, 86, 26, 88, 80, 8, 48], ⟨138, true, (274399/1000000)⟩⟩, ⟨.polynomial 104, [81, 10, 25, 89, 29, 87, 49], ⟨389, true, (216081/1000000)⟩⟩, ⟨.polynomial 29, [82, 93, 22, 87, 38, 41, 71], ⟨128, true, (24207/62500)⟩⟩, ⟨.polynomial 105, [83, 93, 23, 87, 39, 9, 72], ⟨268, true, (23403/200000)⟩⟩, ⟨.polynomial 31, [83, 85, 77, 88, 18, 86, 66], ⟨256, true, (47603/500000)⟩⟩]
def state19 : List Endpoint := [⟨256, true, (47603/500000)⟩, ⟨268, true, (23403/200000)⟩, ⟨128, true, (24207/62500)⟩, ⟨389, true, (216081/1000000)⟩, ⟨138, true, (274399/1000000)⟩, ⟨358, true, (19959/100000)⟩, ⟨46, true, (17657/125000)⟩, ⟨259, true, (72911/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 106, [31, 86, 29, 87, 15, 1, 54], ⟨189, true, (45077/200000)⟩⟩, ⟨.polynomial 107, [79, 23, 16, 63, 82, 38, 47], ⟨145, true, (75609/500000)⟩⟩, ⟨.polynomial 34, [62, 20, 82, 96, 94, 86, 71], ⟨17, true, (65013/250000)⟩⟩, ⟨.polynomial 108, [42, 7, 35, 93, 26, 87, 71], ⟨258, true, (288037/1000000)⟩⟩, ⟨.polynomial 109, [98, 84, 22, 64, 46, 2, 72], ⟨57, true, (170957/1000000)⟩⟩, ⟨.polynomial 110, [82, 49, 61, 3, 1, 85, 70], ⟨257, true, (168297/1000000)⟩⟩, ⟨.polynomial 111, [83, 39, 61, 87, 11, 85, 51], ⟨489, true, (282353/1000000)⟩⟩, ⟨.polynomial 112, [50, 84, 92, 2, 48, 89, 52], ⟨48, true, (362951/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (362951/1000000)⟩, ⟨489, true, (282353/1000000)⟩, ⟨257, true, (168297/1000000)⟩, ⟨57, true, (170957/1000000)⟩, ⟨258, true, (288037/1000000)⟩, ⟨17, true, (65013/250000)⟩, ⟨145, true, (75609/500000)⟩, ⟨189, true, (45077/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 113, [34, 85, 93, 2, 96, 90, 53], ⟨248, true, (38107/250000)⟩⟩, ⟨.polynomial 39, [53, 86, 11, 91, 0, 70, 74], ⟨257, true, (21859/125000)⟩⟩, ⟨.polynomial 40, [54, 61, 25, 0, 46, 92, 82], ⟨157, true, (74017/500000)⟩⟩, ⟨.polynomial 41, [45, 88, 15, 93, 96, 0, 76], ⟨357, true, (127313/1000000)⟩⟩, ⟨.polynomial 42, [104, 29, 91, 33, 52, 89, 78], ⟨79, true, (50603/250000)⟩⟩, ⟨.polynomial 43, [39, 33, 57, 18, 103, 45, 81], ⟨258, true, (297207/1000000)⟩⟩, ⟨.polynomial 44, [36, 31, 93, 0, 52, 91, 80], ⟨279, true, (107833/500000)⟩⟩, ⟨.polynomial 114, [100, 28, 7, 98, 56, 74, 89], ⟨168, true, (221559/1000000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (221559/1000000)⟩, ⟨279, true, (107833/500000)⟩, ⟨258, true, (297207/1000000)⟩, ⟨79, true, (50603/250000)⟩, ⟨357, true, (127313/1000000)⟩, ⟨157, true, (74017/500000)⟩, ⟨257, true, (21859/125000)⟩, ⟨248, true, (38107/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨168, true, (221559/1000000)⟩, ⟨279, true, (107833/500000)⟩, ⟨79, true, (50603/250000)⟩, ⟨357, true, (127313/1000000)⟩, ⟨157, true, (74017/500000)⟩, ⟨257, true, (21859/125000)⟩, ⟨248, true, (38107/250000)⟩, ⟨48, true, (362951/1000000)⟩, ⟨489, true, (282353/1000000)⟩, ⟨17, true, (65013/250000)⟩, ⟨145, true, (75609/500000)⟩, ⟨189, true, (45077/200000)⟩, ⟨256, true, (47603/500000)⟩, ⟨268, true, (23403/200000)⟩, ⟨128, true, (24207/62500)⟩, ⟨389, true, (216081/1000000)⟩, ⟨138, true, (274399/1000000)⟩, ⟨46, true, (17657/125000)⟩, ⟨259, true, (72911/500000)⟩, ⟨789, true, (1541/12500)⟩, ⟨478, true, (51859/500000)⟩, ⟨169, true, (213543/1000000)⟩, ⟨246, true, (189933/1000000)⟩, ⟨346, true, (251233/1000000)⟩, ⟨16, true, (96479/1000000)⟩, ⟨149, true, (2147/15625)⟩, ⟨156, true, (53661/250000)⟩, ⟨359, true, (34947/250000)⟩, ⟨247, true, (77169/500000)⟩, ⟨347, true, (2057/15625)⟩, ⟨234, true, (123923/1000000)⟩, ⟨235, true, (177127/1000000)⟩, ⟨469, true, (353673/1000000)⟩, ⟨148, true, (94613/250000)⟩, ⟨134, true, (533813/1000000)⟩, ⟨127, true, (432119/1000000)⟩, ⟨38, true, (321969/1000000)⟩, ⟨124, true, (179097/250000)⟩, ⟨127, false, (311747/500000)⟩, ⟨379, true, (35007/200000)⟩, ⟨137, true, (162669/500000)⟩, ⟨347, false, (66387/250000)⟩, ⟨146, false, (113567/200000)⟩, ⟨378, true, (130471/1000000)⟩, ⟨346, false, (67659/125000)⟩, ⟨16, false, (103931/500000)⟩, ⟨146, true, (217307/500000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 38, 40, 42, 43, 46, 47, 50, 53, 57, 60, 63, 64, 65, 66, 68, 71, 73, 74, 75, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 115, [33, 68, 14, 32, 6, 21, 55], ⟨689, true, (23507/100000)⟩⟩, ⟨.polynomial 50, [11, 44, 67, 21, 35, 60, 52], ⟨178, true, (225281/1000000)⟩⟩, ⟨.polynomial 51, [32, 13, 39, 17, 74, 10, 52], ⟨289, true, (60179/200000)⟩⟩, ⟨.polynomial 116, [80, 20, 25], ⟨24, true, (424189/1000000)⟩⟩, ⟨.polynomial 117, [81, 77, 17], ⟨28, true, (60603/200000)⟩⟩, ⟨.polynomial 52, [80, 22, 28], ⟨34, true, (485489/1000000)⟩⟩, ⟨.polynomial 118, [81, 30, 71], ⟨13, true, (282479/1000000)⟩⟩, ⟨.polynomial 119, [24, 52, 49], ⟨14, false, (634441/1000000)⟩⟩]
def state22 : List Endpoint := [⟨14, false, (634441/1000000)⟩, ⟨13, true, (282479/1000000)⟩, ⟨34, true, (485489/1000000)⟩, ⟨28, true, (60603/200000)⟩, ⟨24, true, (424189/1000000)⟩, ⟨289, true, (60179/200000)⟩, ⟨178, true, (225281/1000000)⟩, ⟨689, true, (23507/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 56, [82, 17, 70], ⟨14, true, (111513/250000)⟩⟩, ⟨.polynomial 57, [83, 11, 70], ⟨49, true, (97103/250000)⟩⟩, ⟨.polynomial 120, [32, 79, 56], ⟨124, true, (717547/1000000)⟩⟩, ⟨.polynomial 58, [39, 12, 72], ⟨249, true, (115751/250000)⟩⟩, ⟨.polynomial 121, [24, 81, 38], ⟨125, true, (8057/20000)⟩⟩, ⟨.polynomial 59, [82, 26, 13], ⟨128, true, (215787/500000)⟩⟩, ⟨.polynomial 60, [83, 82, 35], ⟨129, true, (399543/1000000)⟩⟩, ⟨.polynomial 122, [44, 18, 79], ⟨345, true, (351961/1000000)⟩⟩]
def state23 : List Endpoint := [⟨345, true, (351961/1000000)⟩, ⟨129, true, (399543/1000000)⟩, ⟨128, true, (215787/500000)⟩, ⟨125, true, (8057/20000)⟩, ⟨249, true, (115751/250000)⟩, ⟨124, true, (717547/1000000)⟩, ⟨49, true, (97103/250000)⟩, ⟨14, true, (111513/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 123, [45, 56, 78], ⟨134, true, (274993/500000)⟩⟩, ⟨.polynomial 61, [46, 56, 78], ⟨349, true, (399683/1000000)⟩⟩, ⟨.polynomial 62, [80, 38, 16], ⟨148, true, (421999/1000000)⟩⟩, ⟨.polynomial 124, [39, 80, 38], ⟨489, true, (159999/500000)⟩⟩, ⟨.polynomial 125, [5, 58], ⟨179, true, (156031/1000000)⟩⟩, ⟨.polynomial 126, [31], ⟨134, false, (424391/500000)⟩⟩, ⟨.polynomial 126, [5], ⟨145, false, (225007/500000)⟩⟩, ⟨.polynomial 127, [7], ⟨135, false, (648039/1000000)⟩⟩]
def state24 : List Endpoint := [⟨135, false, (648039/1000000)⟩, ⟨145, false, (225007/500000)⟩, ⟨134, false, (424391/500000)⟩, ⟨179, true, (156031/1000000)⟩, ⟨489, true, (159999/500000)⟩, ⟨148, true, (421999/1000000)⟩, ⟨349, true, (399683/1000000)⟩, ⟨134, true, (274993/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 46, 41, 101, 60, 94, 91], ⟨368, true, (156027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 38, 98, 102, 16, 14, 6], ⟨146, true, (95149/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 39, 99, 103, 100, 54, 46], ⟨467, true, (52443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [84, 40, 100, 104, 17, 15, 7], ⟨469, true, (89447/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [84, 51, 45, 103, 21, 19], ⟨16, true, (24679/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [21, 91, 38, 103, 25, 18], ⟨247, true, (83681/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [22, 92, 39, 104, 25, 36, 16], ⟨278, true, (10771/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [23, 93, 40, 105, 25, 14], ⟨347, true, (30357/200000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (30357/200000)⟩, ⟨278, true, (10771/50000)⟩, ⟨247, true, (83681/500000)⟩, ⟨16, true, (24679/250000)⟩, ⟨469, true, (89447/250000)⟩, ⟨467, true, (52443/500000)⟩, ⟨146, true, (95149/200000)⟩, ⟨368, true, (156027/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨347, true, (30357/200000)⟩, ⟨278, true, (10771/50000)⟩, ⟨247, true, (83681/500000)⟩, ⟨16, true, (24679/250000)⟩, ⟨469, true, (89447/250000)⟩, ⟨467, true, (52443/500000)⟩, ⟨146, true, (95149/200000)⟩, ⟨368, true, (156027/1000000)⟩, ⟨135, false, (648039/1000000)⟩, ⟨145, false, (225007/500000)⟩, ⟨134, false, (424391/500000)⟩, ⟨179, true, (156031/1000000)⟩, ⟨148, true, (421999/1000000)⟩, ⟨349, true, (399683/1000000)⟩, ⟨134, true, (274993/500000)⟩, ⟨129, true, (399543/1000000)⟩, ⟨128, true, (215787/500000)⟩, ⟨125, true, (8057/20000)⟩, ⟨249, true, (115751/250000)⟩, ⟨124, true, (717547/1000000)⟩, ⟨49, true, (97103/250000)⟩, ⟨14, true, (111513/250000)⟩, ⟨14, false, (634441/1000000)⟩, ⟨34, true, (485489/1000000)⟩, ⟨289, true, (60179/200000)⟩, ⟨178, true, (225281/1000000)⟩, ⟨689, true, (23507/100000)⟩, ⟨168, true, (221559/1000000)⟩, ⟨357, true, (127313/1000000)⟩, ⟨157, true, (74017/500000)⟩, ⟨257, true, (21859/125000)⟩, ⟨248, true, (38107/250000)⟩, ⟨48, true, (362951/1000000)⟩, ⟨17, true, (65013/250000)⟩, ⟨145, true, (75609/500000)⟩, ⟨256, true, (47603/500000)⟩, ⟨389, true, (216081/1000000)⟩, ⟨138, true, (274399/1000000)⟩, ⟨46, true, (17657/125000)⟩, ⟨259, true, (72911/500000)⟩, ⟨246, true, (189933/1000000)⟩, ⟨149, true, (2147/15625)⟩, ⟨359, true, (34947/250000)⟩, ⟨235, true, (177127/1000000)⟩, ⟨127, true, (432119/1000000)⟩, ⟨38, true, (321969/1000000)⟩, ⟨347, false, (66387/250000)⟩, ⟨346, false, (67659/125000)⟩, ⟨16, false, (103931/500000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 31, 32, 35, 36, 37, 38, 39, 41, 42, 44, 47, 48, 49, 50, 54, 57, 59, 63, 67, 68, 73, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [22, 62, 33, 74, 45, 67, 37], ⟨378, true, (76577/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [23, 63, 34, 75, 33, 13], ⟨478, true, (57531/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [58, 8, 71, 42, 58], ⟨246, false, (12087/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [59, 9, 72, 43, 20, 37], ⟨156, true, (118103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 10, 73, 44, 43, 67, 64], ⟨569, true, (60927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [61, 11, 74, 45, 20, 46], ⟨169, true, (9317/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 68, 50, 8, 45, 69, 66], ⟨579, true, (1233/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [60, 1, 75, 76, 65, 28, 27], ⟨46, false, (41243/125000)⟩⟩]
def state26 : List Endpoint := [⟨46, false, (41243/125000)⟩, ⟨579, true, (1233/12500)⟩, ⟨169, true, (9317/40000)⟩, ⟨569, true, (60927/500000)⟩, ⟨156, true, (118103/500000)⟩, ⟨246, false, (12087/40000)⟩, ⟨478, true, (57531/500000)⟩, ⟨378, true, (76577/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 2, 76, 77, 27, 26], ⟨246, true, (191949/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [62, 3, 77, 78, 25, 33], ⟨268, true, (59547/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,5, false⟩, [63, 4, 78, 79, 53, 76, 52], ⟨356, true, (104633/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 5, 79, 80, 67, 52], ⟨146, false, (565367/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [63, 71, 10, 76, 35, 88, 57], ⟨37, true, (102351/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [64, 72, 11, 77, 4, 48, 3], ⟨267, true, (30661/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [65, 73, 12, 78, 32, 53, 38], ⟨279, true, (6331/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [66, 74, 13, 79, 29, 81, 52], ⟨137, true, (196569/500000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (196569/500000)⟩, ⟨279, true, (6331/25000)⟩, ⟨267, true, (30661/250000)⟩, ⟨37, true, (102351/250000)⟩, ⟨146, false, (565367/1000000)⟩, ⟨356, true, (104633/500000)⟩, ⟨268, true, (59547/500000)⟩, ⟨246, true, (191949/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [67, 75, 14, 80, 29, 58, 52], ⟨379, true, (216257/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [68, 76, 15, 81, 23, 13, 44], ⟨167, true, (283497/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [69, 77, 16, 82, 22, 13, 44], ⟨679, true, (201271/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [7, 1, 24, 81, 41, 67], ⟨17, false, (446571/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [8, 2, 25, 82, 17, 89], ⟨267, false, (179157/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 3, 26, 83, 76, 36, 89], ⟨279, false, (464359/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [10, 4, 27, 84, 74, 88, 11], ⟨357, false, (219597/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [11, 5, 28, 85, 33, 88], ⟨137, false, (536399/1000000)⟩⟩]
def state28 : List Endpoint := [⟨137, false, (536399/1000000)⟩, ⟨357, false, (219597/1000000)⟩, ⟨279, false, (464359/1000000)⟩, ⟨267, false, (179157/1000000)⟩, ⟨17, false, (446571/1000000)⟩, ⟨679, true, (201271/1000000)⟩, ⟨167, true, (283497/1000000)⟩, ⟨379, true, (216257/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨137, false, (536399/1000000)⟩, ⟨357, false, (219597/1000000)⟩, ⟨279, false, (464359/1000000)⟩, ⟨267, false, (179157/1000000)⟩, ⟨17, false, (446571/1000000)⟩, ⟨679, true, (201271/1000000)⟩, ⟨167, true, (283497/1000000)⟩, ⟨379, true, (216257/1000000)⟩, ⟨137, true, (196569/500000)⟩, ⟨279, true, (6331/25000)⟩, ⟨267, true, (30661/250000)⟩, ⟨37, true, (102351/250000)⟩, ⟨146, false, (565367/1000000)⟩, ⟨246, true, (191949/1000000)⟩, ⟨46, false, (41243/125000)⟩, ⟨579, true, (1233/12500)⟩, ⟨169, true, (9317/40000)⟩, ⟨478, true, (57531/500000)⟩, ⟨378, true, (76577/500000)⟩, ⟨347, true, (30357/200000)⟩, ⟨278, true, (10771/50000)⟩, ⟨247, true, (83681/500000)⟩, ⟨16, true, (24679/250000)⟩, ⟨467, true, (52443/500000)⟩, ⟨146, true, (95149/200000)⟩, ⟨368, true, (156027/1000000)⟩, ⟨135, false, (648039/1000000)⟩, ⟨145, false, (225007/500000)⟩, ⟨134, false, (424391/500000)⟩, ⟨179, true, (156031/1000000)⟩, ⟨14, true, (111513/250000)⟩, ⟨34, true, (485489/1000000)⟩, ⟨178, true, (225281/1000000)⟩, ⟨168, true, (221559/1000000)⟩, ⟨357, true, (127313/1000000)⟩, ⟨157, true, (74017/500000)⟩, ⟨257, true, (21859/125000)⟩, ⟨248, true, (38107/250000)⟩, ⟨46, true, (17657/125000)⟩, ⟨149, true, (2147/15625)⟩, ⟨347, false, (66387/250000)⟩, ⟨346, false, (67659/125000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 45, 47, 49, 51, 52, 53, 54, 55, 62, 65, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, true⟩, [12, 6, 23, 53, 43, 33], ⟨178, false, (83517/200000)⟩⟩, ⟨.polynomial 128, [67, 23, 57], ⟨13, true, (71179/250000)⟩⟩, ⟨.polynomial 73, [68, 66, 27], ⟨38, true, (342027/1000000)⟩⟩, ⟨.polynomial 76, [24, 39, 58], ⟨245, true, (217617/500000)⟩⟩, ⟨.polynomial 129, [17, 64, 28], ⟨124, true, (380347/500000)⟩⟩, ⟨.polynomial 77, [26, 14, 57], ⟨249, true, (256801/500000)⟩⟩, ⟨.polynomial 79, [66, 16, 12], ⟨127, true, (499141/1000000)⟩⟩, ⟨.polynomial 0, [67, 66, 23], ⟨129, true, (16757/40000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (16757/40000)⟩, ⟨127, true, (499141/1000000)⟩, ⟨249, true, (256801/500000)⟩, ⟨124, true, (380347/500000)⟩, ⟨245, true, (217617/500000)⟩, ⟨38, true, (342027/1000000)⟩, ⟨13, true, (71179/250000)⟩, ⟨178, false, (83517/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 80, [27, 42, 63], ⟨345, true, (186049/500000)⟩⟩, ⟨.polynomial 81, [28, 17, 62], ⟨134, true, (637923/1000000)⟩⟩, ⟨.polynomial 130, [63, 33, 16], ⟨146, true, (481383/1000000)⟩⟩, ⟨.polynomial 84, [64, 28, 43], ⟨148, true, (433343/1000000)⟩⟩, ⟨.polynomial 85, [35, 64, 17], ⟨469, true, (399157/1000000)⟩⟩, ⟨.polynomial 3, [76, 50, 74, 8, 59], ⟨234, true, (34813/250000)⟩⟩, ⟨.polynomial 5, [9, 73, 8, 74, 59], ⟨246, true, (207191/1000000)⟩⟩, ⟨.polynomial 8, [1, 72, 78, 6, 43], ⟨235, true, (200007/1000000)⟩⟩]
def state30 : List Endpoint := [⟨235, true, (200007/1000000)⟩, ⟨246, true, (207191/1000000)⟩, ⟨234, true, (34813/250000)⟩, ⟨469, true, (399157/1000000)⟩, ⟨148, true, (433343/1000000)⟩, ⟨146, true, (481383/1000000)⟩, ⟨134, true, (637923/1000000)⟩, ⟨345, true, (186049/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 92, [12, 55, 11, 70, 63], ⟨145, true, (153229/1000000)⟩⟩, ⟨.polynomial 93, [12, 40, 2, 70, 29], ⟨247, true, (43801/250000)⟩⟩, ⟨.polynomial 18, [9, 69, 75, 72, 45], ⟨359, true, (10923/62500)⟩⟩, ⟨.polynomial 97, [85, 8, 57, 75, 60], ⟨16, true, (5349/50000)⟩⟩, ⟨.polynomial 98, [80, 7, 79, 9, 62], ⟨246, true, (212161/1000000)⟩⟩, ⟨.polynomial 131, [32, 74, 86, 29, 25], ⟨347, true, (41783/250000)⟩⟩, ⟨.polynomial 132, [15, 72, 42, 57, 21], ⟨257, true, (187529/1000000)⟩⟩, ⟨.polynomial 133, [0, 52, 16, 38, 25], ⟨157, true, (2113/12500)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (2113/12500)⟩, ⟨257, true, (187529/1000000)⟩, ⟨347, true, (41783/250000)⟩, ⟨246, true, (212161/1000000)⟩, ⟨16, true, (5349/50000)⟩, ⟨359, true, (10923/62500)⟩, ⟨247, true, (43801/250000)⟩, ⟨145, true, (153229/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨157, true, (2113/12500)⟩, ⟨257, true, (187529/1000000)⟩, ⟨347, true, (41783/250000)⟩, ⟨246, true, (212161/1000000)⟩, ⟨16, true, (5349/50000)⟩, ⟨359, true, (10923/62500)⟩, ⟨247, true, (43801/250000)⟩, ⟨145, true, (153229/1000000)⟩, ⟨235, true, (200007/1000000)⟩, ⟨148, true, (433343/1000000)⟩, ⟨146, true, (481383/1000000)⟩, ⟨134, true, (637923/1000000)⟩, ⟨129, true, (16757/40000)⟩, ⟨127, true, (499141/1000000)⟩, ⟨124, true, (380347/500000)⟩, ⟨38, true, (342027/1000000)⟩, ⟨13, true, (71179/250000)⟩, ⟨178, false, (83517/200000)⟩, ⟨137, false, (536399/1000000)⟩, ⟨357, false, (219597/1000000)⟩, ⟨279, false, (464359/1000000)⟩, ⟨267, false, (179157/1000000)⟩, ⟨379, true, (216257/1000000)⟩, ⟨137, true, (196569/500000)⟩, ⟨267, true, (30661/250000)⟩, ⟨37, true, (102351/250000)⟩, ⟨46, false, (41243/125000)⟩, ⟨579, true, (1233/12500)⟩, ⟨378, true, (76577/500000)⟩, ⟨278, true, (10771/50000)⟩, ⟨135, false, (648039/1000000)⟩, ⟨134, false, (424391/500000)⟩, ⟨179, true, (156031/1000000)⟩, ⟨14, true, (111513/250000)⟩, ⟨34, true, (485489/1000000)⟩, ⟨347, false, (66387/250000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3910138141/7812500000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 31, 32, 34, 35, 38, 39, 42, 44, 50, 52, 53, 54, 55, 64, 66, 67, 68, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 99, [2, 41, 28, 45, 19], ⟨478, true, (67821/500000)⟩⟩, ⟨.polynomial 134, [24, 42, 29, 1, 18], ⟨357, true, (9347/62500)⟩⟩, ⟨.polynomial 134, [25, 43, 30, 2, 21], ⟨178, true, (284389/1000000)⟩⟩, ⟨.polynomial 100, [31, 30, 25, 44, 22], ⟨789, true, (8019/50000)⟩⟩, ⟨.polynomial 103, [15, 56, 13, 58, 51, 8, 30], ⟨138, true, (332107/1000000)⟩⟩, ⟨.polynomial 135, [35, 26, 5, 55, 3, 54, 28], ⟨256, false, (219953/1000000)⟩⟩, ⟨.polynomial 136, [3, 56, 34, 55, 1, 30, 24], ⟨268, true, (75897/500000)⟩⟩, ⟨.polynomial 137, [30, 55, 39, 57, 29, 56, 28], ⟨139, true, (39733/100000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (39733/100000)⟩, ⟨268, true, (75897/500000)⟩, ⟨256, false, (219953/1000000)⟩, ⟨138, true, (332107/1000000)⟩, ⟨789, true, (8019/50000)⟩, ⟨178, true, (284389/1000000)⟩, ⟨357, true, (9347/62500)⟩, ⟨478, true, (67821/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 138, [15, 56, 50, 11, 52, 57, 2], ⟨149, true, (38763/200000)⟩⟩, ⟨.polynomial 139, [9, 57, 36, 58, 51, 33, 3], ⟨179, true, (33007/200000)⟩⟩, ⟨.polynomial 107, [52, 16, 1, 11, 54, 23, 30], ⟨145, true, (106663/500000)⟩⟩, ⟨.polynomial 34, [44, 9, 54, 66, 64, 57, 49], ⟨17, true, (299057/1000000)⟩⟩, ⟨.polynomial 140, [25, 17, 2, 20, 24, 10, 42], ⟨279, true, (11289/40000)⟩⟩, ⟨.polynomial 141, [42, 5, 9, 64, 0, 8, 31], ⟨289, true, (16709/40000)⟩⟩, ⟨.polynomial 109, [69, 57, 12, 47, 39, 3, 45], ⟨57, true, (236327/1000000)⟩⟩, ⟨.polynomial 142, [44, 6, 11, 29, 1, 58, 52], ⟨279, true, (290041/1000000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (290041/1000000)⟩, ⟨57, true, (236327/1000000)⟩, ⟨289, true, (16709/40000)⟩, ⟨279, true, (11289/40000)⟩, ⟨17, true, (299057/1000000)⟩, ⟨145, true, (106663/500000)⟩, ⟨179, true, (33007/200000)⟩, ⟨149, true, (38763/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨279, true, (290041/1000000)⟩, ⟨57, true, (236327/1000000)⟩, ⟨17, true, (299057/1000000)⟩, ⟨145, true, (106663/500000)⟩, ⟨179, true, (33007/200000)⟩, ⟨139, true, (39733/100000)⟩, ⟨268, true, (75897/500000)⟩, ⟨138, true, (332107/1000000)⟩, ⟨789, true, (8019/50000)⟩, ⟨478, true, (67821/500000)⟩, ⟨347, true, (41783/250000)⟩, ⟨246, true, (212161/1000000)⟩, ⟨359, true, (10923/62500)⟩, ⟨247, true, (43801/250000)⟩, ⟨146, true, (481383/1000000)⟩, ⟨134, true, (637923/1000000)⟩, ⟨38, true, (342027/1000000)⟩, ⟨13, true, (71179/250000)⟩, ⟨357, false, (219597/1000000)⟩, ⟨378, true, (76577/500000)⟩, ⟨135, false, (648039/1000000)⟩, ⟨14, true, (111513/250000)⟩, ⟨34, true, (485489/1000000)⟩, ⟨347, false, (66387/250000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨148, false, (139704242359/200000000000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 4, 5, 6, 8, 9, 11, 12, 15, 18, 19, 21, 22, 26, 27, 31, 32, 35, 44, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 68, 69, 72] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 143, [17, 9, 7, 38, 16, 31, 23], ⟨18, true, (381527/1000000)⟩⟩, ⟨.polynomial 144, [31, 11, 6, 33, 13, 32, 21], ⟨479, true, (53043/500000)⟩⟩, ⟨.polynomial 112, [24, 31, 36, 3, 18, 34, 20], ⟨48, true, (22527/50000)⟩⟩, ⟨.polynomial 50, [6, 22, 36, 12, 18, 32, 29], ⟨178, true, (297039/1000000)⟩⟩, ⟨.polynomial 145, [25, 12, 3, 2, 1, 8, 29], ⟨79, true, (133401/500000)⟩⟩, ⟨.polynomial 56, [43, 7, 36], ⟨14, true, (485057/1000000)⟩⟩, ⟨.polynomial 57, [44, 1, 4], ⟨49, true, (14559/31250)⟩⟩, ⟨.polynomial 120, [18, 43, 21], ⟨124, true, (49159/62500)⟩⟩]
def state34 : List Endpoint := [⟨124, true, (49159/62500)⟩, ⟨49, true, (14559/31250)⟩, ⟨14, true, (485057/1000000)⟩, ⟨79, true, (133401/500000)⟩, ⟨178, true, (297039/1000000)⟩, ⟨48, true, (22527/50000)⟩, ⟨479, true, (53043/500000)⟩, ⟨18, true, (381527/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [21, 8, 6], ⟨249, true, (571331/1000000)⟩⟩, ⟨.polynomial 62, [40, 18, 5], ⟨148, true, (525681/1000000)⟩⟩, ⟨.polynomial 124, [19, 8, 18], ⟨489, true, (100527/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [39, 17, 48, 50, 5, 3, 1], ⟨146, true, (135373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [40, 18, 49, 51, 5, 3, 1], ⟨469, true, (111799/250000)⟩⟩]
def state35 : List Endpoint := [⟨469, true, (111799/250000)⟩, ⟨146, true, (135373/250000)⟩, ⟨489, true, (100527/250000)⟩, ⟨148, true, (525681/1000000)⟩, ⟨249, true, (571331/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨124, false, (5443245371/6250000000)⟩, ⟨146, true, (135373/250000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (212161/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨469, true, (111799/250000)⟩, ⟨169, false, (385981/1000000)⟩]
def zeroTest : BaryTest := ⟨(2,4,1),6,6,9,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-4322212531049/5443245371000000) := by decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate35 (⟨124, false, (5443245371/6250000000)⟩) (by decide +kernel), hstate35 (⟨146, true, (135373/250000)⟩) (by decide +kernel), hstate35 (⟨126, true, (93/1000)⟩) (by decide +kernel), hstate35 (⟨246, true, (212161/1000000)⟩) (by decide +kernel), hstate35 (⟨269, true, (93/1000)⟩) (by decide +kernel), hstate35 (⟨469, true, (111799/250000)⟩) (by decide +kernel), hstate35 (⟨169, false, (385981/1000000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmmm
