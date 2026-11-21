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

/-! The scalar contradiction of the AB/EF route Rpppmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmppm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (77979120507/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (86671/100000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8584151379/25000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (197619237/625000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (86671/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((86671/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (40274172883/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((40274172883/50000000000))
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
    cap_seed hs (2,3,5) true (334619/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((334619/500000))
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
    cap_seed hs (0,3,9) true (181790472973/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((181790472973/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (13047290001/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13047290001/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (13329/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-13329/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (197619237/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-197619237/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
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
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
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
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(1,[35, 368]), (-1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(1,[124, 169]), (-1,[126, 149]), (-1,[129, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C86.terms (by
      have h := p.upper_area.1
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C87.terms (by
      have h := p.upper_area.2
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 57, 40], ⟨247, false, (246747/500000)⟩⟩, ⟨.polynomial 1, [80, 69, 79, 71, 17], ⟨15, true, (27377/250000)⟩⟩, ⟨.polynomial 2, [81, 68, 79, 73, 19], ⟨56, true, (158169/1000000)⟩⟩, ⟨.polynomial 3, [67, 63, 65, 64, 9], ⟨234, true, (111243/1000000)⟩⟩, ⟨.polynomial 4, [65, 54, 63, 59, 9], ⟨246, true, (158203/1000000)⟩⟩, ⟨.polynomial 5, [84, 52, 81, 54, 25], ⟨358, true, (24679/200000)⟩⟩, ⟨.polynomial 6, [84, 53, 82, 54, 26], ⟨138, true, (96113/500000)⟩⟩, ⟨.polynomial 7, [93, 43, 80, 68, 21], ⟨247, true, (123413/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (123413/1000000)⟩, ⟨138, true, (96113/500000)⟩, ⟨358, true, (24679/200000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨56, true, (158169/1000000)⟩, ⟨15, true, (27377/250000)⟩, ⟨247, false, (246747/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 43, 69, 55, 12], ⟨248, true, (4399/40000)⟩⟩, ⟨.polynomial 9, [94, 54, 88, 66, 21], ⟨57, true, (135211/1000000)⟩⟩, ⟨.polynomial 10, [89, 40, 8, 54, 12], ⟨59, true, (109719/1000000)⟩⟩, ⟨.polynomial 11, [76, 41, 69, 55, 13], ⟨259, true, (140469/1000000)⟩⟩, ⟨.polynomial 12, [90, 47, 87, 5, 16], ⟨18, true, (6051/40000)⟩⟩, ⟨.polynomial 13, [74, 43, 66, 54, 20], ⟨149, true, (122233/1000000)⟩⟩, ⟨.polynomial 14, [96, 50, 87, 68, 13], ⟨17, true, (26289/250000)⟩⟩, ⟨.polynomial 15, [91, 50, 2, 62, 16], ⟨48, true, (66601/500000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (66601/500000)⟩, ⟨17, true, (26289/250000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨18, true, (6051/40000)⟩, ⟨259, true, (140469/1000000)⟩, ⟨59, true, (109719/1000000)⟩, ⟨57, true, (135211/1000000)⟩, ⟨248, true, (4399/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 92, 51, 103, 7, 94, 36], ⟨128, true, (4743/15625)⟩⟩, ⟨.polynomial 17, [45, 104, 67, 96, 5, 94, 33], ⟨256, true, (104383/1000000)⟩⟩, ⟨.polynomial 18, [83, 91, 63, 104, 75, 98, 33], ⟨237, true, (4713/40000)⟩⟩, ⟨.polynomial 19, [74, 91, 69, 94, 72, 93, 43], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [81, 86, 55, 103, 11, 89, 26], ⟨46, true, (123817/1000000)⟩⟩, ⟨.polynomial 21, [56, 103, 4, 94, 12, 6, 30], ⟨78, true, (13507/100000)⟩⟩, ⟨.polynomial 22, [99, 78, 88, 87, 98, 4, 45], ⟨368, true, (23483/200000)⟩⟩, ⟨.polynomial 23, [98, 80, 59, 108, 96, 81, 33], ⟨17, true, (61683/500000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (61683/500000)⟩, ⟨368, true, (23483/200000)⟩, ⟨78, true, (13507/100000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (4713/40000)⟩, ⟨256, true, (104383/1000000)⟩, ⟨128, true, (4743/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [61, 81, 58, 82, 60, 6, 34], ⟨167, true, (99467/1000000)⟩⟩, ⟨.polynomial 25, [104, 78, 69, 109, 14, 89, 32], ⟨39, true, (75737/250000)⟩⟩, ⟨.polynomial 26, [5, 79, 59, 110, 98, 81, 35], ⟨69, true, (397/4000)⟩⟩, ⟨.polynomial 27, [106, 77, 71, 110, 16, 90, 43], ⟨256, true, (1904/15625)⟩⟩, ⟨.polynomial 28, [72, 110, 17, 9, 2, 85, 47], ⟨279, true, (68617/500000)⟩⟩, ⟨.polynomial 29, [108, 61, 23, 102, 105, 69, 42], ⟨347, true, (60191/500000)⟩⟩, ⟨.polynomial 30, [91, 56, 16, 87, 83, 70, 38], ⟨157, true, (1868/15625)⟩⟩, ⟨.polynomial 31, [110, 56, 25, 7, 107, 0, 44], ⟨137, true, (8347/62500)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (8347/62500)⟩, ⟨157, true, (1868/15625)⟩, ⟨347, true, (60191/500000)⟩, ⟨279, true, (68617/500000)⟩, ⟨256, true, (1904/15625)⟩, ⟨69, true, (397/4000)⟩, ⟨39, true, (75737/250000)⟩, ⟨167, true, (99467/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [28, 7, 80, 84, 96, 66, 41], ⟨367, true, (93221/1000000)⟩⟩, ⟨.polynomial 33, [79, 99, 31, 10, 111, 62, 52], ⟨168, true, (19433/125000)⟩⟩, ⟨.polynomial 34, [30, 14, 82, 84, 98, 67, 43], ⟨369, true, (154511/1000000)⟩⟩, ⟨.polynomial 35, [118, 14, 30], ⟨24, true, (18751/50000)⟩⟩, ⟨.polynomial 36, [119, 9, 86], ⟨29, true, (1141/4000)⟩⟩, ⟨.polynomial 37, [114, 104, 4], ⟨37, true, (279221/1000000)⟩⟩, ⟨.polynomial 38, [115, 104, 15], ⟨38, true, (60683/200000)⟩⟩, ⟨.polynomial 39, [116, 12, 4], ⟨39, true, (346761/1000000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (346761/1000000)⟩, ⟨38, true, (60683/200000)⟩, ⟨37, true, (279221/1000000)⟩, ⟨29, true, (1141/4000)⟩, ⟨24, true, (18751/50000)⟩, ⟨369, true, (154511/1000000)⟩, ⟨168, true, (19433/125000)⟩, ⟨367, true, (93221/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨39, true, (346761/1000000)⟩, ⟨38, true, (60683/200000)⟩, ⟨37, true, (279221/1000000)⟩, ⟨29, true, (1141/4000)⟩, ⟨24, true, (18751/50000)⟩, ⟨168, true, (19433/125000)⟩, ⟨137, true, (8347/62500)⟩, ⟨157, true, (1868/15625)⟩, ⟨347, true, (60191/500000)⟩, ⟨279, true, (68617/500000)⟩, ⟨256, true, (1904/15625)⟩, ⟨69, true, (397/4000)⟩, ⟨17, true, (61683/500000)⟩, ⟨78, true, (13507/100000)⟩, ⟨46, true, (123817/1000000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (4713/40000)⟩, ⟨48, true, (66601/500000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨259, true, (140469/1000000)⟩, ⟨59, true, (109719/1000000)⟩, ⟨57, true, (135211/1000000)⟩, ⟨248, true, (4399/40000)⟩, ⟨247, true, (123413/1000000)⟩, ⟨358, true, (24679/200000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨56, true, (158169/1000000)⟩, ⟨15, true, (27377/250000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨135, false, (86671/100000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 24, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 95, 97, 101, 102, 103, 104, 106, 108, 109, 113, 117, 118, 119, 121, 123, 124, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [85, 12, 61], ⟨14, true, (154683/500000)⟩⟩, ⟨.polynomial 41, [22, 14, 56], ⟨58, true, (363281/1000000)⟩⟩, ⟨.polynomial 42, [18, 79, 71], ⟨235, true, (12153/40000)⟩⟩, ⟨.polynomial 43, [26, 12, 61], ⟨249, true, (353647/1000000)⟩⟩, ⟨.polynomial 44, [80, 79, 9], ⟨128, true, (42683/125000)⟩⟩, ⟨.polynomial 45, [81, 79, 20], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 46, [14, 72, 64], ⟨349, true, (153191/500000)⟩⟩, ⟨.polynomial 47, [14, 62, 60], ⟨158, true, (19097/62500)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (19097/62500)⟩, ⟨349, true, (153191/500000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨128, true, (42683/125000)⟩, ⟨249, true, (353647/1000000)⟩, ⟨235, true, (12153/40000)⟩, ⟨58, true, (363281/1000000)⟩, ⟨14, true, (154683/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 33, 22, 98, 9, 87, 79], ⟨368, true, (141243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [60, 19, 36, 99, 92, 3, 66], ⟨169, true, (70089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 84, 21, 100, 31, 87, 64], ⟨567, true, (99973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 80, 32, 13, 28, 82, 74], ⟨478, true, (97313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [58, 79, 96, 98, 29, 83, 72], ⟨468, true, (126103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [58, 4, 95, 99, 101, 11], ⟨56, true, (17187/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [59, 5, 96, 100, 61, 38], ⟨356, false, (564869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [60, 6, 97, 101, 100, 23, 3], ⟨467, true, (12269/125000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (12269/125000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨56, true, (17187/100000)⟩, ⟨468, true, (126103/1000000)⟩, ⟨478, true, (97313/1000000)⟩, ⟨567, true, (99973/1000000)⟩, ⟨169, true, (70089/500000)⟩, ⟨368, true, (141243/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [61, 7, 98, 102, 44, 86, 8], ⟨156, true, (2507/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [60, 81, 38, 102, 99, 4, 73], ⟨678, true, (31139/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [60, 79, 30, 103, 22, 96], ⟨247, true, (16949/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [61, 80, 31, 104, 108, 41, 14], ⟨278, true, (6431/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 75, 33, 41, 112, 17, 99], ⟨237, true, (126619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [61, 90, 98, 0, 113, 68], ⟨37, false, (76613/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [62, 91, 99, 1, 25, 22, 42], ⟨79, true, (167051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 90, 99, 103, 42, 91, 80], ⟨569, true, (4069/31250)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (4069/31250)⟩, ⟨79, true, (167051/1000000)⟩, ⟨37, false, (76613/125000)⟩, ⟨237, true, (126619/1000000)⟩, ⟨278, true, (6431/40000)⟩, ⟨247, true, (16949/125000)⟩, ⟨678, true, (31139/250000)⟩, ⟨156, true, (2507/12500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 88, 101, 5, 98, 83, 0], ⟨679, true, (125881/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 15, 99, 101, 103, 21], ⟨246, true, (8517/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 16, 100, 102, 52, 98, 19], ⟨346, true, (202117/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 17, 101, 103, 64, 45], ⟨146, false, (113567/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 89, 34, 36, 96, 90, 85], ⟨579, true, (112903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 87, 95, 37, 116, 28, 112], ⟨17, true, (2179/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 88, 96, 38, 111, 108, 24], ⟨127, true, (82469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [62, 89, 97, 39, 111, 5, 105], ⟨267, true, (101929/1000000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (101929/1000000)⟩, ⟨127, true, (82469/250000)⟩, ⟨17, true, (2179/15625)⟩, ⟨579, true, (112903/1000000)⟩, ⟨146, false, (113567/200000)⟩, ⟨346, true, (202117/1000000)⟩, ⟨246, true, (8517/50000)⟩, ⟨679, true, (125881/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨267, true, (101929/1000000)⟩, ⟨127, true, (82469/250000)⟩, ⟨17, true, (2179/15625)⟩, ⟨579, true, (112903/1000000)⟩, ⟨146, false, (113567/200000)⟩, ⟨346, true, (202117/1000000)⟩, ⟨246, true, (8517/50000)⟩, ⟨679, true, (125881/1000000)⟩, ⟨79, true, (167051/1000000)⟩, ⟨37, false, (76613/125000)⟩, ⟨278, true, (6431/40000)⟩, ⟨678, true, (31139/250000)⟩, ⟨156, true, (2507/12500)⟩, ⟨467, true, (12269/125000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨56, true, (17187/100000)⟩, ⟨567, true, (99973/1000000)⟩, ⟨169, true, (70089/500000)⟩, ⟨368, true, (141243/1000000)⟩, ⟨235, true, (12153/40000)⟩, ⟨38, true, (60683/200000)⟩, ⟨137, true, (8347/62500)⟩, ⟨157, true, (1868/15625)⟩, ⟨256, true, (1904/15625)⟩, ⟨46, true, (123817/1000000)⟩, ⟨59, true, (109719/1000000)⟩, ⟨248, true, (4399/40000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨135, false, (86671/100000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 21, 22, 23, 29, 33, 38, 39, 42, 46, 52, 54, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [28, 22, 21, 62, 64, 57, 54], ⟨478, true, (56479/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [28, 51, 52, 23, 81, 80, 21], ⟨37, true, (332237/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [29, 52, 53, 24, 17, 78, 76], ⟨67, true, (51203/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [30, 53, 54, 25, 22, 76, 74], ⟨237, true, (70163/500000)⟩⟩, ⟨.polynomial 48, [84, 46], ⟨58, true, (12073/31250)⟩⟩, ⟨.polynomial 49, [75, 36], ⟨249, true, (386401/1000000)⟩⟩, ⟨.polynomial 50, [3, 22], ⟨35, true, (709229/1000000)⟩⟩, ⟨.polynomial 51, [7, 20], ⟨124, true, (706931/1000000)⟩⟩]
def state9 : List Endpoint := [⟨124, true, (706931/1000000)⟩, ⟨35, true, (709229/1000000)⟩, ⟨249, true, (386401/1000000)⟩, ⟨58, true, (12073/31250)⟩, ⟨237, true, (70163/500000)⟩, ⟨67, true, (51203/500000)⟩, ⟨37, true, (332237/1000000)⟩, ⟨478, true, (56479/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [89, 32, 14], ⟨24, true, (387157/1000000)⟩⟩, ⟨.polynomial 53, [90, 24, 32], ⟨25, true, (193363/500000)⟩⟩, ⟨.polynomial 54, [91, 7, 10], ⟨27, true, (59467/200000)⟩⟩, ⟨.polynomial 55, [89, 35, 16], ⟨34, true, (209467/500000)⟩⟩, ⟨.polynomial 56, [90, 86, 30], ⟨38, true, (327243/1000000)⟩⟩, ⟨.polynomial 57, [90, 15, 68], ⟨14, true, (20341/62500)⟩⟩, ⟨.polynomial 58, [91, 22, 67], ⟨49, true, (353051/1000000)⟩⟩, ⟨.polynomial 59, [11, 84, 77], ⟨235, true, (163163/500000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (163163/500000)⟩, ⟨49, true, (353051/1000000)⟩, ⟨14, true, (20341/62500)⟩, ⟨38, true, (327243/1000000)⟩, ⟨34, true, (209467/500000)⟩, ⟨27, true, (59467/200000)⟩, ⟨25, true, (193363/500000)⟩, ⟨24, true, (387157/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [39, 84, 28], ⟨125, true, (51927/125000)⟩⟩, ⟨.polynomial 61, [86, 27, 68], ⟨258, true, (13871/40000)⟩⟩, ⟨.polynomial 62, [86, 85, 35], ⟨129, true, (163089/500000)⟩⟩, ⟨.polynomial 63, [81, 79, 22], ⟨359, true, (298903/1000000)⟩⟩, ⟨.polynomial 64, [75, 19, 70], ⟨148, true, (149479/500000)⟩⟩, ⟨.polynomial 65, [34, 74, 28], ⟨469, true, (317033/1000000)⟩⟩, ⟨.polynomial 66, [38, 73, 33], ⟨568, true, (317529/1000000)⟩⟩, ⟨.polynomial 1, [16, 98, 102, 48, 64], ⟨15, true, (116867/1000000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (116867/1000000)⟩, ⟨568, true, (317529/1000000)⟩, ⟨469, true, (317033/1000000)⟩, ⟨148, true, (149479/500000)⟩, ⟨359, true, (298903/1000000)⟩, ⟨129, true, (163089/500000)⟩, ⟨258, true, (13871/40000)⟩, ⟨125, true, (51927/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [17, 98, 102, 19, 66], ⟨56, true, (178093/1000000)⟩⟩, ⟨.polynomial 3, [98, 51, 96, 17, 57], ⟨234, true, (7409/62500)⟩⟩, ⟨.polynomial 4, [18, 93, 20, 94, 57], ⟨246, true, (22221/125000)⟩⟩, ⟨.polynomial 5, [20, 91, 14, 93, 72], ⟨358, true, (8307/62500)⟩⟩, ⟨.polynomial 67, [16, 7, 14, 92, 58], ⟨48, true, (35787/200000)⟩⟩, ⟨.polynomial 8, [3, 8, 21, 93, 59], ⟨248, true, (4657/40000)⟩⟩, ⟨.polynomial 68, [22, 43, 3, 85, 34], ⟨247, true, (15131/100000)⟩⟩, ⟨.polynomial 10, [24, 83, 7, 11, 59], ⟨59, true, (23281/200000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (23281/200000)⟩, ⟨247, true, (15131/100000)⟩, ⟨248, true, (4657/40000)⟩, ⟨48, true, (35787/200000)⟩, ⟨358, true, (8307/62500)⟩, ⟨246, true, (22221/125000)⟩, ⟨234, true, (7409/62500)⟩, ⟨56, true, (178093/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [25, 48, 7, 94, 46], ⟨57, true, (154843/1000000)⟩⟩, ⟨.polynomial 13, [25, 85, 14, 92, 66], ⟨149, true, (131143/1000000)⟩⟩, ⟨.polynomial 16, [26, 21, 13, 117, 4, 113, 79], ⟨128, true, (35373/100000)⟩⟩, ⟨.polynomial 70, [58, 22, 12, 118, 17, 113, 79], ⟨268, true, (11729/100000)⟩⟩, ⟨.polynomial 18, [20, 113, 98, 27, 105, 24, 76], ⟨237, true, (15263/100000)⟩⟩, ⟨.polynomial 19, [105, 22, 104, 23, 18, 61, 86], ⟨169, true, (149981/1000000)⟩⟩, ⟨.polynomial 20, [30, 112, 17, 119, 8, 114, 70], ⟨46, true, (64157/500000)⟩⟩, ⟨.polynomial 21, [18, 28, 4, 116, 9, 41, 74], ⟨78, true, (1981/12500)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (1981/12500)⟩, ⟨46, true, (64157/500000)⟩, ⟨169, true, (149981/1000000)⟩, ⟨237, true, (15263/100000)⟩, ⟨268, true, (11729/100000)⟩, ⟨128, true, (35373/100000)⟩, ⟨149, true, (131143/1000000)⟩, ⟨57, true, (154843/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨78, true, (1981/12500)⟩, ⟨46, true, (64157/500000)⟩, ⟨169, true, (149981/1000000)⟩, ⟨237, true, (15263/100000)⟩, ⟨268, true, (11729/100000)⟩, ⟨149, true, (131143/1000000)⟩, ⟨57, true, (154843/1000000)⟩, ⟨59, true, (23281/200000)⟩, ⟨247, true, (15131/100000)⟩, ⟨248, true, (4657/40000)⟩, ⟨48, true, (35787/200000)⟩, ⟨358, true, (8307/62500)⟩, ⟨246, true, (22221/125000)⟩, ⟨234, true, (7409/62500)⟩, ⟨56, true, (178093/1000000)⟩, ⟨15, true, (116867/1000000)⟩, ⟨568, true, (317529/1000000)⟩, ⟨469, true, (317033/1000000)⟩, ⟨148, true, (149479/500000)⟩, ⟨359, true, (298903/1000000)⟩, ⟨129, true, (163089/500000)⟩, ⟨258, true, (13871/40000)⟩, ⟨125, true, (51927/125000)⟩, ⟨235, true, (163163/500000)⟩, ⟨49, true, (353051/1000000)⟩, ⟨14, true, (20341/62500)⟩, ⟨38, true, (327243/1000000)⟩, ⟨27, true, (59467/200000)⟩, ⟨25, true, (193363/500000)⟩, ⟨124, true, (706931/1000000)⟩, ⟨35, true, (709229/1000000)⟩, ⟨67, true, (51203/500000)⟩, ⟨37, true, (332237/1000000)⟩, ⟨478, true, (56479/500000)⟩, ⟨267, true, (101929/1000000)⟩, ⟨127, true, (82469/250000)⟩, ⟨579, true, (112903/1000000)⟩, ⟨37, false, (76613/125000)⟩, ⟨256, true, (1904/15625)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨135, false, (86671/100000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨13, false, (3177445531/5000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 37, 38, 39, 40, 41, 43, 49, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [86, 21, 82, 23, 26, 38, 60], ⟨368, true, (74257/500000)⟩⟩, ⟨.polynomial 23, [26, 79, 66, 29, 86, 23, 49], ⟨17, true, (15433/100000)⟩⟩, ⟨.polynomial 25, [32, 22, 21, 91, 9, 83, 47], ⟨39, true, (35311/100000)⟩⟩, ⟨.polynomial 26, [4, 23, 20, 92, 27, 80, 50], ⟨69, true, (11961/100000)⟩⟩, ⟨.polynomial 27, [34, 80, 23, 92, 11, 84, 57], ⟨256, true, (126563/1000000)⟩⟩, ⟨.polynomial 28, [24, 32, 12, 8, 2, 83, 61], ⟨279, true, (16093/100000)⟩⟩, ⟨.polynomial 29, [36, 39, 17, 91, 32, 74, 56], ⟨347, true, (36277/250000)⟩⟩, ⟨.polynomial 30, [36, 43, 12, 85, 27, 75, 53], ⟨157, true, (359/2500)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (359/2500)⟩, ⟨347, true, (36277/250000)⟩, ⟨279, true, (16093/100000)⟩, ⟨256, true, (126563/1000000)⟩, ⟨69, true, (11961/100000)⟩, ⟨39, true, (35311/100000)⟩, ⟨17, true, (15433/100000)⟩, ⟨368, true, (74257/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [38, 69, 19, 6, 34, 0, 58], ⟨137, true, (15757/100000)⟩⟩, ⟨.polynomial 33, [81, 91, 24, 8, 96, 25, 65], ⟨168, true, (173057/1000000)⟩⟩, ⟨.polynomial 34, [23, 12, 84, 86, 91, 27, 57], ⟨369, true, (1727/10000)⟩⟩, ⟨.polynomial 71, [99, 93, 15], ⟨28, true, (30329/100000)⟩⟩, ⟨.polynomial 36, [100, 8, 88], ⟨29, true, (30561/100000)⟩⟩, ⟨.polynomial 38, [99, 95, 12], ⟨38, true, (167257/500000)⟩⟩, ⟨.polynomial 39, [100, 10, 3], ⟨39, true, (38531/100000)⟩⟩, ⟨.polynomial 40, [100, 13, 80], ⟨14, true, (34033/100000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (34033/100000)⟩, ⟨39, true, (38531/100000)⟩, ⟨38, true, (167257/500000)⟩, ⟨29, true, (30561/100000)⟩, ⟨28, true, (30329/100000)⟩, ⟨369, true, (1727/10000)⟩, ⟨168, true, (173057/1000000)⟩, ⟨137, true, (15757/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [22, 16, 78], ⟨58, true, (406323/1000000)⟩⟩, ⟨.polynomial 42, [20, 95, 88], ⟨235, true, (33863/100000)⟩⟩, ⟨.polynomial 72, [65, 26, 83], ⟨127, false, (62661/100000)⟩⟩, ⟨.polynomial 43, [27, 13, 83], ⟨249, true, (10131/25000)⟩⟩, ⟨.polynomial 44, [97, 24, 10], ⟨128, true, (383347/1000000)⟩⟩, ⟨.polynomial 45, [98, 97, 23], ⟨129, true, (335981/1000000)⟩⟩, ⟨.polynomial 46, [15, 91, 86], ⟨349, true, (82777/250000)⟩⟩, ⟨.polynomial 47, [15, 85, 84], ⟨158, true, (206/625)⟩⟩]
def state16 : List Endpoint := [⟨158, true, (206/625)⟩, ⟨349, true, (82777/250000)⟩, ⟨129, true, (335981/1000000)⟩, ⟨128, true, (383347/1000000)⟩, ⟨249, true, (10131/25000)⟩, ⟨127, false, (62661/100000)⟩, ⟨235, true, (33863/100000)⟩, ⟨58, true, (406323/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 28, 106, 112, 8, 53, 42], ⟨146, true, (74973/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 29, 107, 113, 110, 33, 58], ⟨467, true, (105911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 30, 108, 114, 24, 61, 87], ⟨167, true, (28967/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 103, 23, 115, 57, 9, 46], ⟨356, true, (75027/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [86, 104, 24, 116, 60, 31, 97], ⟨367, true, (29039/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [87, 105, 25, 117, 35, 107, 65], ⟨567, true, (21301/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [86, 2, 44, 116, 86], ⟨56, false, (15943/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [87, 3, 45, 117, 17, 42], ⟨368, true, (19881/125000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (19881/125000)⟩, ⟨56, false, (15943/40000)⟩, ⟨567, true, (21301/200000)⟩, ⟨367, true, (29039/200000)⟩, ⟨356, true, (75027/200000)⟩, ⟨167, true, (28967/200000)⟩, ⟨467, true, (105911/1000000)⟩, ⟨146, true, (74973/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 102, 116, 118, 42, 105, 50], ⟨468, true, (33929/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [70, 4, 64, 119, 40, 52, 69], ⟨569, true, (14481/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [88, 2, 116, 120, 64, 17], ⟨56, true, (90671/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [89, 3, 117, 121, 91, 46], ⟨356, false, (281661/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [90, 4, 118, 122, 51, 108, 12], ⟨156, true, (52359/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [89, 105, 43, 122, 119, 4, 53], ⟨678, true, (8303/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [89, 103, 36, 123, 26, 47, 17], ⟨278, true, (86991/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [88, 110, 117, 42, 26, 24, 46], ⟨79, true, (36013/200000)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (36013/200000)⟩, ⟨278, true, (86991/500000)⟩, ⟨678, true, (8303/62500)⟩, ⟨156, true, (52359/250000)⟩, ⟨356, false, (281661/500000)⟩, ⟨56, true, (90671/500000)⟩, ⟨569, true, (14481/100000)⟩, ⟨468, true, (33929/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨79, true, (36013/200000)⟩, ⟨278, true, (86991/500000)⟩, ⟨678, true, (8303/62500)⟩, ⟨156, true, (52359/250000)⟩, ⟨356, false, (281661/500000)⟩, ⟨56, true, (90671/500000)⟩, ⟨569, true, (14481/100000)⟩, ⟨368, true, (19881/125000)⟩, ⟨56, false, (15943/40000)⟩, ⟨567, true, (21301/200000)⟩, ⟨367, true, (29039/200000)⟩, ⟨356, true, (75027/200000)⟩, ⟨167, true, (28967/200000)⟩, ⟨467, true, (105911/1000000)⟩, ⟨146, true, (74973/200000)⟩, ⟨349, true, (82777/250000)⟩, ⟨129, true, (335981/1000000)⟩, ⟨128, true, (383347/1000000)⟩, ⟨249, true, (10131/25000)⟩, ⟨127, false, (62661/100000)⟩, ⟨235, true, (33863/100000)⟩, ⟨14, true, (34033/100000)⟩, ⟨39, true, (38531/100000)⟩, ⟨137, true, (15757/100000)⟩, ⟨157, true, (359/2500)⟩, ⟨347, true, (36277/250000)⟩, ⟨279, true, (16093/100000)⟩, ⟨256, true, (126563/1000000)⟩, ⟨17, true, (15433/100000)⟩, ⟨78, true, (1981/12500)⟩, ⟨46, true, (64157/500000)⟩, ⟨149, true, (131143/1000000)⟩, ⟨59, true, (23281/200000)⟩, ⟨247, true, (15131/100000)⟩, ⟨248, true, (4657/40000)⟩, ⟨246, true, (22221/125000)⟩, ⟨234, true, (7409/62500)⟩, ⟨469, true, (317033/1000000)⟩, ⟨148, true, (149479/500000)⟩, ⟨359, true, (298903/1000000)⟩, ⟨124, true, (706931/1000000)⟩, ⟨35, true, (709229/1000000)⟩, ⟨478, true, (56479/500000)⟩, ⟨267, true, (101929/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨135, false, (86671/100000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 31, 32, 33, 34, 35, 38, 40, 41, 45, 47, 48, 49, 52, 53, 57, 58, 59, 69, 70, 73, 74, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [53, 71, 81, 33, 79, 37, 6], ⟨679, true, (135199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [53, 15, 81, 36, 53], ⟨246, false, (80611/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [54, 16, 82, 37, 18, 33], ⟨169, true, (79309/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [22, 15, 46, 83, 37, 41, 45], ⟨468, true, (28803/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [52, 1, 83, 84, 44, 22], ⟨246, true, (180831/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [53, 2, 84, 85, 41, 82, 20], ⟨346, true, (42213/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [54, 3, 85, 86, 58, 37], ⟨146, false, (283193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 75, 30, 32, 46, 76, 73], ⟨579, true, (115033/1000000)⟩⟩]
def state19 : List Endpoint := [⟨579, true, (115033/1000000)⟩, ⟨146, false, (283193/500000)⟩, ⟨346, true, (42213/200000)⟩, ⟨246, true, (180831/1000000)⟩, ⟨468, true, (28803/200000)⟩, ⟨169, true, (79309/500000)⟩, ⟨246, false, (80611/200000)⟩, ⟨679, true, (135199/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [54, 75, 80, 33, 91, 3, 87], ⟨267, true, (5157/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 33, 32, 83, 85, 79, 47], ⟨478, true, (115099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 19, 20, 84, 51, 15], ⟨57, true, (164029/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 23, 24, 79, 51, 6], ⟨247, true, (40471/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [56, 76, 77, 36, 17, 99, 97], ⟨67, true, (20707/200000)⟩⟩, ⟨.polynomial 50, [0, 22], ⟨35, true, (71689/100000)⟩⟩, ⟨.polynomial 51, [5, 27], ⟨124, true, (715901/1000000)⟩⟩, ⟨.polynomial 52, [106, 45, 10], ⟨24, true, (80429/200000)⟩⟩]
def state20 : List Endpoint := [⟨24, true, (80429/200000)⟩, ⟨124, true, (715901/1000000)⟩, ⟨35, true, (71689/100000)⟩, ⟨67, true, (20707/200000)⟩, ⟨247, true, (40471/250000)⟩, ⟨57, true, (164029/1000000)⟩, ⟨478, true, (115099/1000000)⟩, ⟨267, true, (5157/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [107, 21, 43], ⟨25, true, (80181/200000)⟩⟩, ⟨.polynomial 54, [108, 4, 8], ⟨27, true, (11987/40000)⟩⟩, ⟨.polynomial 55, [107, 48, 12], ⟨34, true, (432379/1000000)⟩⟩, ⟨.polynomial 73, [108, 6, 29], ⟨37, true, (34173/100000)⟩⟩, ⟨.polynomial 56, [109, 105, 27], ⟨38, true, (43131/125000)⟩⟩, ⟨.polynomial 58, [109, 21, 88], ⟨49, true, (73213/200000)⟩⟩, ⟨.polynomial 74, [11, 51, 87], ⟨58, true, (415509/1000000)⟩⟩, ⟨.polynomial 0, [11, 104, 94], ⟨245, true, (86971/250000)⟩⟩]
def state21 : List Endpoint := [⟨245, true, (86971/250000)⟩, ⟨58, true, (415509/1000000)⟩, ⟨49, true, (73213/200000)⟩, ⟨38, true, (43131/125000)⟩, ⟨37, true, (34173/100000)⟩, ⟨34, true, (432379/1000000)⟩, ⟨27, true, (11987/40000)⟩, ⟨25, true, (80181/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 75, [12, 50, 91], ⟨249, true, (207907/500000)⟩⟩, ⟨.polynomial 60, [52, 105, 28], ⟨125, true, (428999/1000000)⟩⟩, ⟨.polynomial 61, [107, 27, 91], ⟨258, true, (179991/500000)⟩⟩, ⟨.polynomial 76, [107, 18, 39], ⟨127, true, (13639/40000)⟩⟩, ⟨.polynomial 62, [108, 107, 25], ⟨129, true, (172309/500000)⟩⟩, ⟨.polynomial 63, [103, 101, 21], ⟨359, true, (301033/1000000)⟩⟩, ⟨.polynomial 77, [101, 43, 39], ⟨456, true, (38177/125000)⟩⟩, ⟨.polynomial 64, [99, 21, 95], ⟨148, true, (301099/1000000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (301099/1000000)⟩, ⟨456, true, (38177/125000)⟩, ⟨359, true, (301033/1000000)⟩, ⟨129, true, (172309/500000)⟩, ⟨127, true, (13639/40000)⟩, ⟨258, true, (179991/500000)⟩, ⟨125, true, (428999/1000000)⟩, ⟨249, true, (207907/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨148, true, (301099/1000000)⟩, ⟨456, true, (38177/125000)⟩, ⟨359, true, (301033/1000000)⟩, ⟨129, true, (172309/500000)⟩, ⟨127, true, (13639/40000)⟩, ⟨258, true, (179991/500000)⟩, ⟨125, true, (428999/1000000)⟩, ⟨249, true, (207907/500000)⟩, ⟨245, true, (86971/250000)⟩, ⟨58, true, (415509/1000000)⟩, ⟨49, true, (73213/200000)⟩, ⟨38, true, (43131/125000)⟩, ⟨37, true, (34173/100000)⟩, ⟨34, true, (432379/1000000)⟩, ⟨27, true, (11987/40000)⟩, ⟨25, true, (80181/200000)⟩, ⟨24, true, (80429/200000)⟩, ⟨124, true, (715901/1000000)⟩, ⟨35, true, (71689/100000)⟩, ⟨67, true, (20707/200000)⟩, ⟨478, true, (115099/1000000)⟩, ⟨267, true, (5157/50000)⟩, ⟨579, true, (115033/1000000)⟩, ⟨146, false, (283193/500000)⟩, ⟨468, true, (28803/200000)⟩, ⟨246, false, (80611/200000)⟩, ⟨679, true, (135199/1000000)⟩, ⟨678, true, (8303/62500)⟩, ⟨356, false, (281661/500000)⟩, ⟨56, false, (15943/40000)⟩, ⟨567, true, (21301/200000)⟩, ⟨356, true, (75027/200000)⟩, ⟨467, true, (105911/1000000)⟩, ⟨146, true, (74973/200000)⟩, ⟨128, true, (383347/1000000)⟩, ⟨235, true, (33863/100000)⟩, ⟨14, true, (34033/100000)⟩, ⟨39, true, (38531/100000)⟩, ⟨256, true, (126563/1000000)⟩, ⟨17, true, (15433/100000)⟩, ⟨149, true, (131143/1000000)⟩, ⟨59, true, (23281/200000)⟩, ⟨248, true, (4657/40000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨135, false, (86671/100000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨134, false, (86908937327/100000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 28, 30, 31, 34, 36, 40, 41, 43, 45, 46, 49, 52, 53, 54, 59, 60, 63, 64, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [32, 66, 26], ⟨469, true, (33411/100000)⟩⟩, ⟨.polynomial 66, [31, 65, 28], ⟨568, true, (332353/1000000)⟩⟩, ⟨.polynomial 1, [20, 87, 91, 43, 59], ⟨15, true, (119987/1000000)⟩⟩, ⟨.polynomial 2, [21, 87, 91, 12, 61], ⟨56, true, (184081/1000000)⟩⟩, ⟨.polynomial 3, [87, 46, 85, 21, 52], ⟨234, true, (60891/500000)⟩⟩, ⟨.polynomial 4, [22, 83, 12, 84, 52], ⟨246, true, (23001/125000)⟩⟩, ⟨.polynomial 5, [24, 81, 17, 83, 66], ⟨358, true, (27331/200000)⟩⟩, ⟨.polynomial 67, [20, 7, 43, 82, 53], ⟨48, true, (186217/1000000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (186217/1000000)⟩, ⟨358, true, (27331/200000)⟩, ⟨246, true, (23001/125000)⟩, ⟨234, true, (60891/500000)⟩, ⟨56, true, (184081/1000000)⟩, ⟨15, true, (119987/1000000)⟩, ⟨568, true, (332353/1000000)⟩, ⟨469, true, (33411/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 8, [3, 8, 25, 83, 54], ⟨248, true, (118799/1000000)⟩⟩, ⟨.polynomial 78, [17, 49, 26, 77, 59], ⟨145, true, (131693/1000000)⟩⟩, ⟨.polynomial 68, [27, 42, 4, 77, 33], ⟨247, true, (164083/1000000)⟩⟩, ⟨.polynomial 10, [29, 76, 8, 13, 55], ⟨59, true, (59299/500000)⟩⟩, ⟨.polynomial 69, [30, 42, 8, 85, 40], ⟨57, true, (165929/1000000)⟩⟩, ⟨.polynomial 11, [48, 78, 19, 15, 57], ⟨259, true, (185339/1000000)⟩⟩, ⟨.polynomial 13, [31, 79, 17, 4, 63], ⟨149, true, (5423/40000)⟩⟩, ⟨.polynomial 79, [103, 13, 99, 46, 44], ⟨368, true, (165079/1000000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (165079/1000000)⟩, ⟨149, true, (5423/40000)⟩, ⟨259, true, (185339/1000000)⟩, ⟨57, true, (165929/1000000)⟩, ⟨59, true, (59299/500000)⟩, ⟨247, true, (164083/1000000)⟩, ⟨145, true, (131693/1000000)⟩, ⟨248, true, (118799/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 80, [95, 15, 94, 49, 41], ⟨169, true, (163587/1000000)⟩⟩, ⟨.polynomial 70, [55, 28, 15, 109, 22, 105, 76], ⟨268, true, (4987/40000)⟩⟩, ⟨.polynomial 18, [53, 105, 91, 34, 98, 31, 74], ⟨237, true, (3953/25000)⟩⟩, ⟨.polynomial 20, [36, 103, 19, 109, 10, 105, 67], ⟨46, true, (2029/15625)⟩⟩, ⟨.polynomial 21, [20, 34, 54, 107, 11, 59, 71], ⟨78, true, (20699/125000)⟩⟩, ⟨.polynomial 23, [57, 101, 88, 36, 108, 27, 73], ⟨17, true, (32033/200000)⟩⟩, ⟨.polynomial 26, [2, 25, 21, 113, 32, 101, 73], ⟨69, true, (2523/20000)⟩⟩, ⟨.polynomial 27, [41, 101, 25, 113, 11, 105, 80], ⟨256, true, (15989/125000)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (15989/125000)⟩, ⟨69, true, (2523/20000)⟩, ⟨17, true, (32033/200000)⟩, ⟨78, true, (20699/125000)⟩, ⟨46, true, (2029/15625)⟩, ⟨237, true, (3953/25000)⟩, ⟨268, true, (4987/40000)⟩, ⟨169, true, (163587/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [26, 38, 12, 5, 61, 104, 83], ⟨279, true, (83533/500000)⟩⟩, ⟨.polynomial 81, [90, 107, 28, 56, 11, 97, 74], ⟨369, true, (11743/62500)⟩⟩, ⟨.polynomial 29, [44, 46, 19, 113, 37, 96, 80], ⟨347, true, (37577/250000)⟩⟩, ⟨.polynomial 30, [44, 49, 12, 107, 30, 97, 77], ⟨157, true, (5963/40000)⟩⟩, ⟨.polynomial 82, [103, 114, 20, 100, 39, 61, 88], ⟨168, true, (18839/100000)⟩⟩, ⟨.polynomial 31, [47, 92, 22, 7, 40, 1, 83], ⟨137, true, (165283/1000000)⟩⟩, ⟨.polynomial 71, [120, 114, 12], ⟨28, true, (12427/40000)⟩⟩, ⟨.polynomial 36, [121, 8, 109], ⟨29, true, (6243/20000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (6243/20000)⟩, ⟨28, true, (12427/40000)⟩, ⟨137, true, (165283/1000000)⟩, ⟨168, true, (18839/100000)⟩, ⟨157, true, (5963/40000)⟩, ⟨347, true, (37577/250000)⟩, ⟨369, true, (11743/62500)⟩, ⟨279, true, (83533/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨29, true, (6243/20000)⟩, ⟨28, true, (12427/40000)⟩, ⟨137, true, (165283/1000000)⟩, ⟨168, true, (18839/100000)⟩, ⟨157, true, (5963/40000)⟩, ⟨347, true, (37577/250000)⟩, ⟨369, true, (11743/62500)⟩, ⟨279, true, (83533/500000)⟩, ⟨256, true, (15989/125000)⟩, ⟨69, true, (2523/20000)⟩, ⟨17, true, (32033/200000)⟩, ⟨78, true, (20699/125000)⟩, ⟨46, true, (2029/15625)⟩, ⟨237, true, (3953/25000)⟩, ⟨268, true, (4987/40000)⟩, ⟨169, true, (163587/1000000)⟩, ⟨368, true, (165079/1000000)⟩, ⟨149, true, (5423/40000)⟩, ⟨57, true, (165929/1000000)⟩, ⟨59, true, (59299/500000)⟩, ⟨247, true, (164083/1000000)⟩, ⟨248, true, (118799/1000000)⟩, ⟨358, true, (27331/200000)⟩, ⟨246, true, (23001/125000)⟩, ⟨234, true, (60891/500000)⟩, ⟨56, true, (184081/1000000)⟩, ⟨15, true, (119987/1000000)⟩, ⟨568, true, (332353/1000000)⟩, ⟨469, true, (33411/100000)⟩, ⟨148, true, (301099/1000000)⟩, ⟨456, true, (38177/125000)⟩, ⟨359, true, (301033/1000000)⟩, ⟨127, true, (13639/40000)⟩, ⟨37, true, (34173/100000)⟩, ⟨124, true, (715901/1000000)⟩, ⟨35, true, (71689/100000)⟩, ⟨67, true, (20707/200000)⟩, ⟨478, true, (115099/1000000)⟩, ⟨267, true, (5157/50000)⟩, ⟨579, true, (115033/1000000)⟩, ⟨146, false, (283193/500000)⟩, ⟨468, true, (28803/200000)⟩, ⟨356, false, (281661/500000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 44, 49, 50, 51, 52, 53, 54, 55, 56, 60, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 83, [57, 18, 71], ⟨37, false, (607781/1000000)⟩⟩, ⟨.polynomial 38, [86, 82, 17], ⟨38, true, (351079/1000000)⟩⟩, ⟨.polynomial 39, [87, 11, 8], ⟨39, true, (203519/500000)⟩⟩, ⟨.polynomial 40, [87, 13, 68], ⟨14, true, (69233/200000)⟩⟩, ⟨.polynomial 41, [22, 15, 66], ⟨58, true, (424521/1000000)⟩⟩, ⟨.polynomial 42, [18, 82, 76], ⟨235, true, (8603/25000)⟩⟩, ⟨.polynomial 72, [55, 26, 71], ⟨127, false, (613837/1000000)⟩⟩, ⟨.polynomial 43, [27, 14, 71], ⟨249, true, (424149/1000000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (424149/1000000)⟩, ⟨127, false, (613837/1000000)⟩, ⟨235, true, (8603/25000)⟩, ⟨58, true, (424521/1000000)⟩, ⟨14, true, (69233/200000)⟩, ⟨39, true, (203519/500000)⟩, ⟨38, true, (351079/1000000)⟩, ⟨37, false, (607781/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [84, 22, 11], ⟨128, true, (81213/200000)⟩⟩, ⟨.polynomial 45, [85, 84, 24], ⟨129, true, (349587/1000000)⟩⟩, ⟨.polynomial 46, [15, 79, 74], ⟨349, true, (84077/250000)⟩⟩, ⟨.polynomial 47, [15, 73, 72], ⟨158, true, (13403/40000)⟩⟩, ⟨.polynomial 84, [42, 54], ⟨345, true, (34309/250000)⟩⟩, ⟨.polynomial 85, [43, 53], ⟨145, true, (136321/1000000)⟩⟩, ⟨.polynomial 86, [0], ⟨134, false, (863679/1000000)⟩⟩, ⟨.polynomial 87, [2], ⟨135, false, (215691/250000)⟩⟩]
def state28 : List Endpoint := [⟨135, false, (215691/250000)⟩, ⟨134, false, (863679/1000000)⟩, ⟨145, true, (136321/1000000)⟩, ⟨345, true, (34309/250000)⟩, ⟨158, true, (13403/40000)⟩, ⟨349, true, (84077/250000)⟩, ⟨129, true, (349587/1000000)⟩, ⟨128, true, (81213/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 30, 97, 103, 12, 50, 45], ⟨146, true, (94873/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 31, 98, 104, 101, 37, 54], ⟨467, true, (108371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [78, 32, 99, 105, 28, 50, 79], ⟨167, true, (3719/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 94, 28, 106, 54, 13, 50], ⟨356, true, (379393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [79, 95, 29, 107, 53, 33, 89], ⟨367, true, (148687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 96, 30, 108, 39, 98, 60], ⟨567, true, (6793/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [79, 2, 47, 107, 20, 44], ⟨368, true, (21043/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [22, 2, 59, 108, 42, 54, 62], ⟨569, true, (14759/100000)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (14759/100000)⟩, ⟨368, true, (21043/125000)⟩, ⟨567, true, (6793/62500)⟩, ⟨367, true, (148687/1000000)⟩, ⟨356, true, (379393/1000000)⟩, ⟨167, true, (3719/25000)⟩, ⟨467, true, (108371/1000000)⟩, ⟨146, true, (94873/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [80, 1, 105, 109, 59, 19], ⟨56, true, (92773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [81, 2, 106, 110, 82, 47], ⟨356, false, (281357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [82, 3, 107, 111, 52, 98, 14], ⟨156, true, (212431/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [81, 95, 45, 111, 108, 68, 54], ⟨678, true, (17191/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [81, 93, 38, 112, 29, 49, 19], ⟨278, true, (44893/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [80, 100, 106, 42, 29, 26, 48], ⟨79, true, (185577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [80, 98, 107, 50, 105, 58, 6], ⟨679, true, (69591/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [80, 14, 107, 54, 21, 48], ⟨169, true, (33361/200000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (33361/200000)⟩, ⟨679, true, (69591/500000)⟩, ⟨79, true, (185577/1000000)⟩, ⟨278, true, (44893/250000)⟩, ⟨678, true, (17191/125000)⟩, ⟨156, true, (212431/1000000)⟩, ⟨356, false, (281357/500000)⟩, ⟨56, true, (92773/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [25, 13, 70, 108, 53, 61, 69], ⟨468, true, (9203/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [78, 1, 108, 109, 67, 25], ⟨246, true, (46341/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [79, 2, 109, 110, 58, 108, 23], ⟨346, true, (42819/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [80, 3, 110, 111, 84, 52], ⟨146, false, (113133/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 101, 38, 41, 67, 102, 99], ⟨579, true, (577/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [81, 101, 106, 42, 116, 3, 112], ⟨267, true, (6479/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 42, 40, 109, 111, 105, 67], ⟨478, true, (115431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 17, 18, 110, 74, 14], ⟨57, true, (42283/250000)⟩⟩]
def state31 : List Endpoint := [⟨57, true, (42283/250000)⟩, ⟨478, true, (115431/1000000)⟩, ⟨267, true, (6479/62500)⟩, ⟨579, true, (577/5000)⟩, ⟨146, false, (113133/200000)⟩, ⟨346, true, (42819/200000)⟩, ⟨246, true, (46341/250000)⟩, ⟨468, true, (9203/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨57, true, (42283/250000)⟩, ⟨478, true, (115431/1000000)⟩, ⟨267, true, (6479/62500)⟩, ⟨579, true, (577/5000)⟩, ⟨146, false, (113133/200000)⟩, ⟨346, true, (42819/200000)⟩, ⟨246, true, (46341/250000)⟩, ⟨468, true, (9203/62500)⟩, ⟨169, true, (33361/200000)⟩, ⟨679, true, (69591/500000)⟩, ⟨79, true, (185577/1000000)⟩, ⟨278, true, (44893/250000)⟩, ⟨678, true, (17191/125000)⟩, ⟨156, true, (212431/1000000)⟩, ⟨356, false, (281357/500000)⟩, ⟨56, true, (92773/500000)⟩, ⟨368, true, (21043/125000)⟩, ⟨567, true, (6793/62500)⟩, ⟨367, true, (148687/1000000)⟩, ⟨356, true, (379393/1000000)⟩, ⟨167, true, (3719/25000)⟩, ⟨467, true, (108371/1000000)⟩, ⟨146, true, (94873/250000)⟩, ⟨135, false, (215691/250000)⟩, ⟨134, false, (863679/1000000)⟩, ⟨145, true, (136321/1000000)⟩, ⟨345, true, (34309/250000)⟩, ⟨128, true, (81213/200000)⟩, ⟨235, true, (8603/25000)⟩, ⟨14, true, (69233/200000)⟩, ⟨39, true, (203519/500000)⟩, ⟨157, true, (5963/40000)⟩, ⟨279, true, (83533/500000)⟩, ⟨256, true, (15989/125000)⟩, ⟨17, true, (32033/200000)⟩, ⟨78, true, (20699/125000)⟩, ⟨46, true, (2029/15625)⟩, ⟨59, true, (59299/500000)⟩, ⟨248, true, (118799/1000000)⟩, ⟨124, true, (715901/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 34, 36, 37, 44, 47, 48, 50, 51, 52, 59, 61, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 20, 21, 62, 39, 6], ⟨247, true, (41907/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [41, 59, 60, 32, 16, 81, 79], ⟨67, true, (104037/1000000)⟩⟩, ⟨.polynomial 50, [0, 19], ⟨35, true, (28783/40000)⟩⟩, ⟨.polynomial 51, [5, 24], ⟨124, true, (143777/200000)⟩⟩, ⟨.polynomial 52, [88, 40, 10], ⟨24, true, (20411/50000)⟩⟩, ⟨.polynomial 53, [89, 20, 38], ⟨25, true, (203229/500000)⟩⟩, ⟨.polynomial 54, [90, 4, 8], ⟨27, true, (300701/1000000)⟩⟩, ⟨.polynomial 55, [89, 43, 12], ⟨34, true, (436951/1000000)⟩⟩]
def state32 : List Endpoint := [⟨34, true, (436951/1000000)⟩, ⟨27, true, (300701/1000000)⟩, ⟨25, true, (203229/500000)⟩, ⟨24, true, (20411/50000)⟩, ⟨124, true, (143777/200000)⟩, ⟨35, true, (28783/40000)⟩, ⟨67, true, (104037/1000000)⟩, ⟨247, true, (41907/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 73, [90, 6, 26], ⟨37, true, (86431/250000)⟩⟩, ⟨.polynomial 56, [91, 87, 25], ⟨38, true, (44293/125000)⟩⟩, ⟨.polynomial 58, [91, 20, 71], ⟨49, true, (371577/1000000)⟩⟩, ⟨.polynomial 74, [11, 46, 70], ⟨58, true, (106931/250000)⟩⟩, ⟨.polynomial 75, [11, 44, 73], ⟨249, true, (213847/500000)⟩⟩, ⟨.polynomial 60, [46, 86, 26], ⟨125, true, (433343/1000000)⟩⟩, ⟨.polynomial 61, [88, 25, 73], ⟨258, true, (91393/250000)⟩⟩, ⟨.polynomial 76, [88, 17, 35], ⟨127, true, (21589/62500)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (21589/62500)⟩, ⟨258, true, (91393/250000)⟩, ⟨125, true, (433343/1000000)⟩, ⟨249, true, (213847/500000)⟩, ⟨58, true, (106931/250000)⟩, ⟨49, true, (371577/1000000)⟩, ⟨38, true, (44293/125000)⟩, ⟨37, true, (86431/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [89, 88, 24], ⟨129, true, (70561/200000)⟩⟩, ⟨.polynomial 63, [85, 83, 20], ⟨359, true, (1507/5000)⟩⟩, ⟨.polynomial 77, [83, 39, 35], ⟨456, true, (310059/1000000)⟩⟩, ⟨.polynomial 64, [81, 20, 77], ⟨148, true, (301431/1000000)⟩⟩, ⟨.polynomial 65, [41, 81, 29], ⟨469, true, (340553/1000000)⟩⟩, ⟨.polynomial 66, [38, 80, 33], ⟨568, true, (21201/62500)⟩⟩, ⟨.polynomial 1, [19, 101, 105, 59, 74], ⟨15, true, (121029/1000000)⟩⟩, ⟨.polynomial 2, [20, 101, 105, 11, 76], ⟨56, true, (186503/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (186503/1000000)⟩, ⟨15, true, (121029/1000000)⟩, ⟨568, true, (21201/62500)⟩, ⟨469, true, (340553/1000000)⟩, ⟨148, true, (301431/1000000)⟩, ⟨456, true, (310059/1000000)⟩, ⟨359, true, (1507/5000)⟩, ⟨129, true, (70561/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 3, [101, 62, 99, 20, 67], ⟨234, true, (122937/1000000)⟩⟩, ⟨.polynomial 4, [21, 97, 12, 98, 67], ⟨246, true, (7457/40000)⟩⟩, ⟨.polynomial 5, [23, 96, 16, 52, 81], ⟨358, true, (140157/1000000)⟩⟩, ⟨.polynomial 88, [109, 0, 17, 46, 81], ⟨368, true, (170149/1000000)⟩⟩, ⟨.polynomial 67, [20, 8, 57, 98, 52], ⟨48, true, (94887/500000)⟩⟩, ⟨.polynomial 8, [4, 9, 25, 99, 53], ⟨248, true, (60157/500000)⟩⟩, ⟨.polynomial 68, [26, 51, 4, 92, 34], ⟨247, true, (84187/500000)⟩⟩, ⟨.polynomial 10, [28, 91, 8, 13, 54], ⟨59, true, (23969/200000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (23969/200000)⟩, ⟨247, true, (84187/500000)⟩, ⟨248, true, (60157/500000)⟩, ⟨48, true, (94887/500000)⟩, ⟨368, true, (170149/1000000)⟩, ⟨358, true, (140157/1000000)⟩, ⟨246, true, (7457/40000)⟩, ⟨234, true, (122937/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 69, [29, 49, 8, 100, 46], ⟨57, true, (169809/1000000)⟩⟩, ⟨.polynomial 11, [61, 93, 19, 15, 56], ⟨259, true, (94239/500000)⟩⟩, ⟨.polynomial 13, [30, 94, 17, 59, 78], ⟨149, true, (69597/500000)⟩⟩, ⟨.polynomial 89, [108, 0, 18, 57, 81], ⟨169, true, (168593/1000000)⟩⟩, ⟨.polynomial 70, [69, 26, 14, 122, 21, 118, 90], ⟨268, true, (1599/12500)⟩⟩, ⟨.polynomial 18, [65, 118, 105, 32, 111, 29, 88], ⟨237, true, (32059/200000)⟩⟩, ⟨.polynomial 20, [34, 116, 18, 122, 8, 118, 81], ⟨46, true, (130409/1000000)⟩⟩, ⟨.polynomial 21, [19, 32, 66, 120, 9, 73, 85], ⟨78, true, (169561/1000000)⟩⟩]
def state36 : List Endpoint := [⟨78, true, (169561/1000000)⟩, ⟨46, true, (130409/1000000)⟩, ⟨237, true, (32059/200000)⟩, ⟨268, true, (1599/12500)⟩, ⟨169, true, (168593/1000000)⟩, ⟨149, true, (69597/500000)⟩, ⟨259, true, (94239/500000)⟩, ⟨57, true, (169809/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨78, true, (169561/1000000)⟩, ⟨46, true, (130409/1000000)⟩, ⟨237, true, (32059/200000)⟩, ⟨268, true, (1599/12500)⟩, ⟨169, true, (168593/1000000)⟩, ⟨149, true, (69597/500000)⟩, ⟨259, true, (94239/500000)⟩, ⟨57, true, (169809/1000000)⟩, ⟨59, true, (23969/200000)⟩, ⟨247, true, (84187/500000)⟩, ⟨248, true, (60157/500000)⟩, ⟨48, true, (94887/500000)⟩, ⟨368, true, (170149/1000000)⟩, ⟨358, true, (140157/1000000)⟩, ⟨246, true, (7457/40000)⟩, ⟨234, true, (122937/1000000)⟩, ⟨56, true, (186503/1000000)⟩, ⟨15, true, (121029/1000000)⟩, ⟨568, true, (21201/62500)⟩, ⟨469, true, (340553/1000000)⟩, ⟨148, true, (301431/1000000)⟩, ⟨456, true, (310059/1000000)⟩, ⟨359, true, (1507/5000)⟩, ⟨129, true, (70561/200000)⟩, ⟨127, true, (21589/62500)⟩, ⟨125, true, (433343/1000000)⟩, ⟨49, true, (371577/1000000)⟩, ⟨38, true, (44293/125000)⟩, ⟨37, true, (86431/250000)⟩, ⟨27, true, (300701/1000000)⟩, ⟨25, true, (203229/500000)⟩, ⟨124, true, (143777/200000)⟩, ⟨35, true, (28783/40000)⟩, ⟨67, true, (104037/1000000)⟩, ⟨478, true, (115431/1000000)⟩, ⟨267, true, (6479/62500)⟩, ⟨579, true, (577/5000)⟩, ⟨146, false, (113133/200000)⟩, ⟨468, true, (9203/62500)⟩, ⟨356, false, (281357/500000)⟩, ⟨356, true, (379393/1000000)⟩, ⟨146, true, (94873/250000)⟩, ⟨14, true, (69233/200000)⟩, ⟨39, true, (203519/500000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 31, 33, 34, 36, 37, 38, 41, 42, 43, 44, 47, 54, 59, 62, 69, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 23, [42, 78, 66, 30, 85, 25, 51], ⟨17, true, (162319/1000000)⟩⟩, ⟨.polynomial 26, [2, 24, 20, 90, 27, 78, 51], ⟨69, true, (128871/1000000)⟩⟩, ⟨.polynomial 27, [34, 78, 24, 90, 10, 82, 58], ⟨256, true, (32099/250000)⟩⟩, ⟨.polynomial 28, [25, 32, 11, 5, 46, 81, 61], ⟨279, true, (17041/100000)⟩⟩, ⟨.polynomial 81, [68, 84, 27, 44, 10, 75, 52], ⟨369, true, (193779/1000000)⟩⟩, ⟨.polynomial 29, [37, 39, 18, 90, 32, 74, 58], ⟨347, true, (3809/25000)⟩⟩, ⟨.polynomial 30, [37, 42, 11, 84, 29, 75, 55], ⟨157, true, (37769/250000)⟩⟩, ⟨.polynomial 82, [81, 91, 18, 78, 34, 48, 66], ⟨168, true, (195007/1000000)⟩⟩]
def state37 : List Endpoint := [⟨168, true, (195007/1000000)⟩, ⟨157, true, (37769/250000)⟩, ⟨347, true, (3809/25000)⟩, ⟨369, true, (193779/1000000)⟩, ⟨279, true, (17041/100000)⟩, ⟨256, true, (32099/250000)⟩, ⟨69, true, (128871/1000000)⟩, ⟨17, true, (162319/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [40, 70, 21, 7, 35, 1, 61], ⟨137, true, (16907/100000)⟩⟩, ⟨.polynomial 71, [97, 91, 12], ⟨28, true, (981/3125)⟩⟩, ⟨.polynomial 36, [98, 8, 86], ⟨29, true, (314871/1000000)⟩⟩, ⟨.polynomial 83, [69, 18, 83], ⟨37, false, (603901/1000000)⟩⟩, ⟨.polynomial 38, [98, 94, 24], ⟨38, true, (356149/1000000)⟩⟩, ⟨.polynomial 39, [99, 11, 8], ⟨39, true, (8313/20000)⟩⟩, ⟨.polynomial 40, [99, 13, 80], ⟨14, true, (348319/1000000)⟩⟩, ⟨.polynomial 41, [22, 15, 78], ⟨58, true, (43237/100000)⟩⟩]
def state38 : List Endpoint := [⟨58, true, (43237/100000)⟩, ⟨14, true, (348319/1000000)⟩, ⟨39, true, (8313/20000)⟩, ⟨38, true, (356149/1000000)⟩, ⟨37, false, (603901/1000000)⟩, ⟨29, true, (314871/1000000)⟩, ⟨28, true, (981/3125)⟩, ⟨137, true, (16907/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [18, 94, 88], ⟨235, true, (69259/200000)⟩⟩, ⟨.polynomial 72, [67, 26, 83], ⟨127, false, (304773/500000)⟩⟩, ⟨.polynomial 43, [27, 14, 83], ⟨249, true, (53973/125000)⟩⟩, ⟨.polynomial 44, [96, 22, 11], ⟨128, true, (415927/1000000)⟩⟩, ⟨.polynomial 45, [97, 96, 24], ⟨129, true, (354593/1000000)⟩⟩, ⟨.polynomial 46, [15, 91, 86], ⟨349, true, (8459/25000)⟩⟩, ⟨.polynomial 47, [15, 85, 84], ⟨158, true, (84269/250000)⟩⟩, ⟨.polynomial 84, [44, 62], ⟨345, true, (139507/1000000)⟩⟩]
def state39 : List Endpoint := [⟨345, true, (139507/1000000)⟩, ⟨158, true, (84269/250000)⟩, ⟨349, true, (8459/25000)⟩, ⟨129, true, (354593/1000000)⟩, ⟨128, true, (415927/1000000)⟩, ⟨249, true, (53973/125000)⟩, ⟨127, false, (304773/500000)⟩, ⟨235, true, (69259/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 85, [45, 61], ⟨145, true, (34653/250000)⟩⟩, ⟨.polynomial 86, [0], ⟨134, false, (215347/250000)⟩⟩, ⟨.polynomial 87, [2], ⟨135, false, (860493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 30, 109, 115, 12, 58, 47], ⟨146, true, (190467/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 31, 110, 116, 113, 37, 62], ⟨467, true, (54567/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [90, 32, 111, 117, 28, 53, 91], ⟨167, true, (150369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [90, 106, 28, 118, 62, 13, 52], ⟨356, true, (190383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [91, 107, 29, 119, 59, 33, 101], ⟨367, true, (150159/1000000)⟩⟩]
def state40 : List Endpoint := [⟨367, true, (150159/1000000)⟩, ⟨356, true, (190383/500000)⟩, ⟨167, true, (150369/1000000)⟩, ⟨467, true, (54567/500000)⟩, ⟨146, true, (190467/500000)⟩, ⟨135, false, (860493/1000000)⟩, ⟨134, false, (215347/250000)⟩, ⟨145, true, (34653/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [92, 108, 30, 120, 39, 110, 68], ⟨567, true, (10939/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [91, 2, 49, 119, 20, 46], ⟨368, true, (171503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [22, 2, 67, 120, 42, 56, 70], ⟨569, true, (37137/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [92, 1, 117, 121, 67, 19], ⟨56, true, (93629/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [93, 2, 118, 122, 94, 49], ⟨356, false, (17567/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [94, 3, 119, 123, 54, 110, 14], ⟨156, true, (10673/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [93, 107, 45, 123, 120, 76, 56], ⟨678, true, (8721/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [93, 105, 38, 124, 29, 49, 19], ⟨278, true, (36473/200000)⟩⟩]
def state41 : List Endpoint := [⟨278, true, (36473/200000)⟩, ⟨678, true, (8721/62500)⟩, ⟨156, true, (10673/50000)⟩, ⟨356, false, (17567/31250)⟩, ⟨56, true, (93629/500000)⟩, ⟨569, true, (37137/250000)⟩, ⟨368, true, (171503/1000000)⟩, ⟨567, true, (10939/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨278, true, (36473/200000)⟩, ⟨678, true, (8721/62500)⟩, ⟨156, true, (10673/50000)⟩, ⟨356, false, (17567/31250)⟩, ⟨56, true, (93629/500000)⟩, ⟨569, true, (37137/250000)⟩, ⟨368, true, (171503/1000000)⟩, ⟨567, true, (10939/100000)⟩, ⟨367, true, (150159/1000000)⟩, ⟨356, true, (190383/500000)⟩, ⟨167, true, (150369/1000000)⟩, ⟨467, true, (54567/500000)⟩, ⟨146, true, (190467/500000)⟩, ⟨135, false, (860493/1000000)⟩, ⟨134, false, (215347/250000)⟩, ⟨145, true, (34653/250000)⟩, ⟨345, true, (139507/1000000)⟩, ⟨349, true, (8459/25000)⟩, ⟨129, true, (354593/1000000)⟩, ⟨128, true, (415927/1000000)⟩, ⟨249, true, (53973/125000)⟩, ⟨127, false, (304773/500000)⟩, ⟨235, true, (69259/200000)⟩, ⟨14, true, (348319/1000000)⟩, ⟨39, true, (8313/20000)⟩, ⟨29, true, (314871/1000000)⟩, ⟨137, true, (16907/100000)⟩, ⟨157, true, (37769/250000)⟩, ⟨347, true, (3809/25000)⟩, ⟨279, true, (17041/100000)⟩, ⟨256, true, (32099/250000)⟩, ⟨17, true, (162319/1000000)⟩, ⟨78, true, (169561/1000000)⟩, ⟨46, true, (130409/1000000)⟩, ⟨237, true, (32059/200000)⟩, ⟨149, true, (69597/500000)⟩, ⟨59, true, (23969/200000)⟩, ⟨247, true, (84187/500000)⟩, ⟨248, true, (60157/500000)⟩, ⟨246, true, (7457/40000)⟩, ⟨234, true, (122937/1000000)⟩, ⟨469, true, (340553/1000000)⟩, ⟨148, true, (301431/1000000)⟩, ⟨359, true, (1507/5000)⟩, ⟨124, true, (143777/200000)⟩, ⟨35, true, (28783/40000)⟩, ⟨478, true, (115431/1000000)⟩, ⟨267, true, (6479/62500)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 33, 34, 36, 37, 39, 40, 41, 42, 45, 48, 49, 50, 54, 55, 59, 60, 62, 71, 72, 74, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [56, 76, 82, 34, 25, 24, 36], ⟨79, true, (47013/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [56, 74, 83, 38, 81, 42, 6], ⟨679, true, (70323/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [56, 14, 83, 41, 20, 37], ⟨169, true, (4249/25000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [24, 13, 50, 84, 41, 45, 49], ⟨468, true, (37067/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [54, 1, 84, 85, 48, 24], ⟨246, true, (18709/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [55, 2, 85, 86, 45, 84, 22], ⟨346, true, (26901/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 3, 86, 87, 60, 41], ⟨146, false, (565077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 77, 33, 35, 50, 78, 75], ⟨579, true, (115499/1000000)⟩⟩]
def state42 : List Endpoint := [⟨579, true, (115499/1000000)⟩, ⟨146, false, (565077/1000000)⟩, ⟨346, true, (26901/125000)⟩, ⟨246, true, (18709/100000)⟩, ⟨468, true, (37067/250000)⟩, ⟨169, true, (4249/25000)⟩, ⟨679, true, (70323/500000)⟩, ⟨79, true, (47013/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [57, 77, 82, 36, 92, 3, 88], ⟨267, true, (103863/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 36, 35, 85, 87, 81, 51], ⟨478, true, (57763/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 17, 18, 86, 55, 14], ⟨57, true, (42751/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 21, 22, 81, 55, 6], ⟨247, true, (16963/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [60, 78, 79, 39, 16, 100, 98], ⟨67, true, (104241/1000000)⟩⟩, ⟨.polynomial 50, [0, 20], ⟨35, true, (720481/1000000)⟩⟩, ⟨.polynomial 51, [5, 25], ⟨124, true, (719847/1000000)⟩⟩, ⟨.polynomial 52, [107, 48, 10], ⟨24, true, (410499/1000000)⟩⟩]
def state43 : List Endpoint := [⟨24, true, (410499/1000000)⟩, ⟨124, true, (719847/1000000)⟩, ⟨35, true, (720481/1000000)⟩, ⟨67, true, (104241/1000000)⟩, ⟨247, true, (16963/100000)⟩, ⟨57, true, (42751/250000)⟩, ⟨478, true, (57763/500000)⟩, ⟨267, true, (103863/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [108, 20, 46], ⟨25, true, (204327/500000)⟩⟩, ⟨.polynomial 54, [109, 4, 8], ⟨27, true, (18819/62500)⟩⟩, ⟨.polynomial 55, [108, 51, 12], ⟨34, true, (438617/1000000)⟩⟩, ⟨.polynomial 73, [109, 6, 27], ⟨37, true, (1737/5000)⟩⟩, ⟨.polynomial 56, [110, 106, 26], ⟨38, true, (357503/1000000)⟩⟩, ⟨.polynomial 58, [110, 20, 90], ⟨49, true, (93513/250000)⟩⟩, ⟨.polynomial 74, [11, 54, 89], ⟨58, true, (86713/200000)⟩⟩, ⟨.polynomial 75, [11, 52, 92], ⟨249, true, (5413/12500)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (5413/12500)⟩, ⟨58, true, (86713/200000)⟩, ⟨49, true, (93513/250000)⟩, ⟨38, true, (357503/1000000)⟩, ⟨37, true, (1737/5000)⟩, ⟨34, true, (438617/1000000)⟩, ⟨27, true, (18819/62500)⟩, ⟨25, true, (204327/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨249, true, (5413/12500)⟩, ⟨58, true, (86713/200000)⟩, ⟨49, true, (93513/250000)⟩, ⟨38, true, (357503/1000000)⟩, ⟨37, true, (1737/5000)⟩, ⟨34, true, (438617/1000000)⟩, ⟨27, true, (18819/62500)⟩, ⟨25, true, (204327/500000)⟩, ⟨24, true, (410499/1000000)⟩, ⟨124, true, (719847/1000000)⟩, ⟨35, true, (720481/1000000)⟩, ⟨67, true, (104241/1000000)⟩, ⟨478, true, (57763/500000)⟩, ⟨267, true, (103863/1000000)⟩, ⟨579, true, (115499/1000000)⟩, ⟨146, false, (565077/1000000)⟩, ⟨468, true, (37067/250000)⟩, ⟨169, true, (4249/25000)⟩, ⟨679, true, (70323/500000)⟩, ⟨278, true, (36473/200000)⟩, ⟨678, true, (8721/62500)⟩, ⟨156, true, (10673/50000)⟩, ⟨356, false, (17567/31250)⟩, ⟨567, true, (10939/100000)⟩, ⟨356, true, (190383/500000)⟩, ⟨167, true, (150369/1000000)⟩, ⟨467, true, (54567/500000)⟩, ⟨146, true, (190467/500000)⟩, ⟨135, false, (860493/1000000)⟩, ⟨134, false, (215347/250000)⟩, ⟨145, true, (34653/250000)⟩, ⟨345, true, (139507/1000000)⟩, ⟨128, true, (415927/1000000)⟩, ⟨235, true, (69259/200000)⟩, ⟨14, true, (348319/1000000)⟩, ⟨39, true, (8313/20000)⟩, ⟨256, true, (32099/250000)⟩, ⟨17, true, (162319/1000000)⟩, ⟨59, true, (23969/200000)⟩, ⟨248, true, (60157/500000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 43, 46, 47, 48, 54, 55, 60, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [36, 73, 21], ⟨125, true, (54357/125000)⟩⟩, ⟨.polynomial 61, [75, 20, 60], ⟨258, true, (73673/200000)⟩⟩, ⟨.polynomial 76, [75, 15, 27], ⟨127, true, (10851/31250)⟩⟩, ⟨.polynomial 62, [76, 75, 20], ⟨129, true, (8899/25000)⟩⟩, ⟨.polynomial 63, [72, 70, 18], ⟨359, true, (301499/1000000)⟩⟩, ⟨.polynomial 77, [70, 31, 28], ⟨456, true, (77881/250000)⟩⟩, ⟨.polynomial 64, [68, 18, 64], ⟨148, true, (150763/500000)⟩⟩, ⟨.polynomial 65, [33, 68, 25], ⟨469, true, (17139/50000)⟩⟩]
def state45 : List Endpoint := [⟨469, true, (17139/50000)⟩, ⟨148, true, (150763/500000)⟩, ⟨456, true, (77881/250000)⟩, ⟨359, true, (301499/1000000)⟩, ⟨129, true, (8899/25000)⟩, ⟨127, true, (10851/31250)⟩, ⟨258, true, (73673/200000)⟩, ⟨125, true, (54357/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 66, [31, 67, 28], ⟨568, true, (170963/500000)⟩⟩, ⟨.polynomial 1, [19, 88, 92, 47, 61], ⟨15, true, (7597/62500)⟩⟩, ⟨.polynomial 2, [20, 88, 92, 11, 63], ⟨56, true, (469/2500)⟩⟩, ⟨.polynomial 3, [88, 50, 86, 20, 54], ⟨234, true, (123567/1000000)⟩⟩, ⟨.polynomial 4, [21, 84, 12, 85, 54], ⟨246, true, (187451/1000000)⟩⟩, ⟨.polynomial 5, [23, 83, 16, 44, 68], ⟨358, true, (14177/100000)⟩⟩, ⟨.polynomial 88, [96, 0, 17, 38, 68], ⟨368, true, (172271/1000000)⟩⟩, ⟨.polynomial 67, [20, 8, 49, 85, 44], ⟨48, true, (95571/500000)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (95571/500000)⟩, ⟨368, true, (172271/1000000)⟩, ⟨358, true, (14177/100000)⟩, ⟨246, true, (187451/1000000)⟩, ⟨234, true, (123567/1000000)⟩, ⟨56, true, (469/2500)⟩, ⟨15, true, (7597/62500)⟩, ⟨568, true, (170963/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 8, [4, 9, 25, 86, 45], ⟨248, true, (30243/250000)⟩⟩, ⟨.polynomial 68, [26, 43, 4, 79, 32], ⟨247, true, (1359/8000)⟩⟩, ⟨.polynomial 90, [25, 13, 56, 51, 72], ⟨259, true, (190041/1000000)⟩⟩, ⟨.polynomial 10, [29, 79, 9, 14, 47], ⟨59, true, (120457/1000000)⟩⟩, ⟨.polynomial 69, [30, 43, 9, 88, 42], ⟨57, true, (171237/1000000)⟩⟩, ⟨.polynomial 13, [30, 81, 17, 51, 65], ⟨149, true, (140811/1000000)⟩⟩, ⟨.polynomial 89, [95, 0, 18, 49, 68], ⟨169, true, (17073/100000)⟩⟩, ⟨.polynomial 70, [59, 26, 14, 109, 21, 105, 77], ⟨268, true, (129177/1000000)⟩⟩]
def state47 : List Endpoint := [⟨268, true, (129177/1000000)⟩, ⟨169, true, (17073/100000)⟩, ⟨149, true, (140811/1000000)⟩, ⟨57, true, (171237/1000000)⟩, ⟨59, true, (120457/1000000)⟩, ⟨259, true, (190041/1000000)⟩, ⟨247, true, (1359/8000)⟩, ⟨248, true, (30243/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 18, [57, 105, 92, 32, 98, 29, 75], ⟨237, true, (1007/6250)⟩⟩, ⟨.polynomial 20, [34, 103, 18, 109, 8, 105, 68], ⟨46, true, (26121/200000)⟩⟩, ⟨.polynomial 21, [19, 32, 58, 107, 9, 63, 72], ⟨78, true, (171207/1000000)⟩⟩, ⟨.polynomial 23, [61, 101, 89, 34, 108, 26, 74], ⟨17, true, (163121/1000000)⟩⟩, ⟨.polynomial 26, [2, 24, 20, 113, 30, 101, 74], ⟨69, true, (64963/500000)⟩⟩, ⟨.polynomial 27, [39, 101, 24, 113, 9, 105, 81], ⟨256, true, (64289/500000)⟩⟩, ⟨.polynomial 28, [25, 36, 10, 5, 65, 104, 84], ⟨279, true, (21467/125000)⟩⟩, ⟨.polynomial 81, [91, 107, 27, 55, 12, 98, 75], ⟨369, true, (48999/250000)⟩⟩]
def state48 : List Endpoint := [⟨369, true, (48999/250000)⟩, ⟨279, true, (21467/125000)⟩, ⟨256, true, (64289/500000)⟩, ⟨69, true, (64963/500000)⟩, ⟨17, true, (163121/1000000)⟩, ⟨78, true, (171207/1000000)⟩, ⟨46, true, (26121/200000)⟩, ⟨237, true, (1007/6250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 29, [42, 44, 18, 113, 35, 97, 81], ⟨347, true, (2392/15625)⟩⟩, ⟨.polynomial 30, [42, 47, 11, 107, 29, 98, 78], ⟨157, true, (151811/1000000)⟩⟩, ⟨.polynomial 82, [104, 114, 18, 101, 37, 61, 89], ⟨168, true, (4931/25000)⟩⟩, ⟨.polynomial 31, [45, 93, 21, 7, 38, 1, 84], ⟨137, true, (170487/1000000)⟩⟩, ⟨.polynomial 71, [120, 114, 12], ⟨28, true, (315177/1000000)⟩⟩, ⟨.polynomial 36, [121, 8, 109], ⟨29, true, (157963/500000)⟩⟩, ⟨.polynomial 83, [92, 17, 106], ⟨37, false, (602473/1000000)⟩⟩, ⟨.polynomial 38, [121, 117, 24], ⟨38, true, (358271/1000000)⟩⟩]
def state49 : List Endpoint := [⟨38, true, (358271/1000000)⟩, ⟨37, false, (602473/1000000)⟩, ⟨29, true, (157963/500000)⟩, ⟨28, true, (315177/1000000)⟩, ⟨137, true, (170487/1000000)⟩, ⟨168, true, (4931/25000)⟩, ⟨157, true, (151811/1000000)⟩, ⟨347, true, (2392/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨38, true, (358271/1000000)⟩, ⟨37, false, (602473/1000000)⟩, ⟨29, true, (157963/500000)⟩, ⟨28, true, (315177/1000000)⟩, ⟨137, true, (170487/1000000)⟩, ⟨168, true, (4931/25000)⟩, ⟨157, true, (151811/1000000)⟩, ⟨347, true, (2392/15625)⟩, ⟨369, true, (48999/250000)⟩, ⟨279, true, (21467/125000)⟩, ⟨256, true, (64289/500000)⟩, ⟨69, true, (64963/500000)⟩, ⟨17, true, (163121/1000000)⟩, ⟨78, true, (171207/1000000)⟩, ⟨46, true, (26121/200000)⟩, ⟨237, true, (1007/6250)⟩, ⟨268, true, (129177/1000000)⟩, ⟨169, true, (17073/100000)⟩, ⟨149, true, (140811/1000000)⟩, ⟨57, true, (171237/1000000)⟩, ⟨59, true, (120457/1000000)⟩, ⟨247, true, (1359/8000)⟩, ⟨248, true, (30243/250000)⟩, ⟨358, true, (14177/100000)⟩, ⟨246, true, (187451/1000000)⟩, ⟨234, true, (123567/1000000)⟩, ⟨56, true, (469/2500)⟩, ⟨15, true, (7597/62500)⟩, ⟨568, true, (170963/500000)⟩, ⟨469, true, (17139/50000)⟩, ⟨148, true, (150763/500000)⟩, ⟨456, true, (77881/250000)⟩, ⟨359, true, (301499/1000000)⟩, ⟨127, true, (10851/31250)⟩, ⟨37, true, (1737/5000)⟩, ⟨124, true, (719847/1000000)⟩, ⟨35, true, (720481/1000000)⟩, ⟨67, true, (104241/1000000)⟩, ⟨478, true, (57763/500000)⟩, ⟨267, true, (103863/1000000)⟩, ⟨579, true, (115499/1000000)⟩, ⟨146, false, (565077/1000000)⟩, ⟨468, true, (37067/250000)⟩, ⟨356, false, (17567/31250)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 44, 49, 50, 51, 52, 53, 54, 55, 56, 62, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 39, [86, 11, 8], ⟨39, true, (209461/500000)⟩⟩, ⟨.polynomial 40, [86, 13, 67], ⟨14, true, (349121/1000000)⟩⟩, ⟨.polynomial 41, [21, 15, 65], ⟨58, true, (108861/250000)⟩⟩, ⟨.polynomial 42, [18, 81, 75], ⟨235, true, (4339/12500)⟩⟩, ⟨.polynomial 72, [54, 25, 70], ⟨127, false, (121609/200000)⟩⟩, ⟨.polynomial 43, [26, 14, 70], ⟨249, true, (434611/1000000)⟩⟩, ⟨.polynomial 44, [83, 22, 11], ⟨128, true, (419417/1000000)⟩⟩, ⟨.polynomial 45, [84, 83, 24], ⟨129, true, (35673/100000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (35673/100000)⟩, ⟨128, true, (419417/1000000)⟩, ⟨249, true, (434611/1000000)⟩, ⟨127, false, (121609/200000)⟩, ⟨235, true, (4339/12500)⟩, ⟨58, true, (108861/250000)⟩, ⟨14, true, (349121/1000000)⟩, ⟨39, true, (209461/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [15, 78, 73], ⟨349, true, (21193/62500)⟩⟩, ⟨.polynomial 47, [15, 72, 71], ⟨158, true, (337811/1000000)⟩⟩, ⟨.polynomial 84, [41, 53], ⟨345, true, (140339/1000000)⟩⟩, ⟨.polynomial 85, [42, 52], ⟨145, true, (69723/500000)⟩⟩, ⟨.polynomial 86, [0], ⟨134, false, (430277/500000)⟩⟩, ⟨.polynomial 87, [2], ⟨135, false, (859661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 30, 96, 102, 12, 49, 44], ⟨146, true, (190719/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 31, 97, 103, 100, 36, 53], ⟨467, true, (109397/1000000)⟩⟩]
def state51 : List Endpoint := [⟨467, true, (109397/1000000)⟩, ⟨146, true, (190719/500000)⟩, ⟨135, false, (859661/1000000)⟩, ⟨134, false, (430277/500000)⟩, ⟨145, true, (69723/500000)⟩, ⟨345, true, (140339/1000000)⟩, ⟨158, true, (337811/1000000)⟩, ⟨349, true, (21193/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 32, 98, 104, 28, 49, 78], ⟨167, true, (30201/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 93, 28, 105, 53, 13, 49], ⟨356, true, (61/160)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 94, 29, 106, 52, 33, 88], ⟨367, true, (150753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 95, 30, 107, 38, 97, 59], ⟨567, true, (54821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [78, 2, 46, 106, 20, 43], ⟨368, true, (172809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [22, 2, 58, 107, 41, 53, 61], ⟨569, true, (148921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 1, 104, 108, 58, 19], ⟨56, true, (37581/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [80, 2, 105, 109, 81, 46], ⟨356, false, (280941/500000)⟩⟩]
def state52 : List Endpoint := [⟨356, false, (280941/500000)⟩, ⟨56, true, (37581/200000)⟩, ⟨569, true, (148921/1000000)⟩, ⟨368, true, (172809/1000000)⟩, ⟨567, true, (54821/500000)⟩, ⟨367, true, (150753/1000000)⟩, ⟨356, true, (61/160)⟩, ⟨167, true, (30201/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [81, 3, 106, 110, 51, 97, 14], ⟨156, true, (53483/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [80, 94, 44, 110, 107, 67, 53], ⟨678, true, (70133/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [80, 92, 38, 111, 29, 48, 19], ⟨278, true, (91729/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [79, 99, 105, 42, 29, 26, 47], ⟨79, true, (23637/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [79, 97, 106, 49, 104, 57, 6], ⟨679, true, (70583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [79, 14, 106, 53, 21, 47], ⟨169, true, (171273/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [25, 13, 69, 107, 52, 60, 68], ⟨468, true, (2973/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [77, 1, 107, 108, 66, 25], ⟨246, true, (93853/500000)⟩⟩]
def state53 : List Endpoint := [⟨246, true, (93853/500000)⟩, ⟨468, true, (2973/20000)⟩, ⟨169, true, (171273/1000000)⟩, ⟨679, true, (70583/500000)⟩, ⟨79, true, (23637/125000)⟩, ⟨278, true, (91729/500000)⟩, ⟨678, true, (70133/500000)⟩, ⟨156, true, (53483/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨246, true, (93853/500000)⟩, ⟨468, true, (2973/20000)⟩, ⟨169, true, (171273/1000000)⟩, ⟨679, true, (70583/500000)⟩, ⟨79, true, (23637/125000)⟩, ⟨278, true, (91729/500000)⟩, ⟨678, true, (70133/500000)⟩, ⟨156, true, (53483/250000)⟩, ⟨356, false, (280941/500000)⟩, ⟨56, true, (37581/200000)⟩, ⟨368, true, (172809/1000000)⟩, ⟨567, true, (54821/500000)⟩, ⟨367, true, (150753/1000000)⟩, ⟨356, true, (61/160)⟩, ⟨167, true, (30201/200000)⟩, ⟨467, true, (109397/1000000)⟩, ⟨146, true, (190719/500000)⟩, ⟨135, false, (859661/1000000)⟩, ⟨134, false, (430277/500000)⟩, ⟨145, true, (69723/500000)⟩, ⟨345, true, (140339/1000000)⟩, ⟨349, true, (21193/62500)⟩, ⟨128, true, (419417/1000000)⟩, ⟨235, true, (4339/12500)⟩, ⟨14, true, (349121/1000000)⟩, ⟨39, true, (209461/500000)⟩, ⟨137, true, (170487/1000000)⟩, ⟨157, true, (151811/1000000)⟩, ⟨347, true, (2392/15625)⟩, ⟨279, true, (21467/125000)⟩, ⟨256, true, (64289/500000)⟩, ⟨17, true, (163121/1000000)⟩, ⟨78, true, (171207/1000000)⟩, ⟨46, true, (26121/200000)⟩, ⟨149, true, (140811/1000000)⟩, ⟨59, true, (120457/1000000)⟩, ⟨248, true, (30243/250000)⟩, ⟨234, true, (123567/1000000)⟩, ⟨148, true, (150763/500000)⟩, ⟨359, true, (301499/1000000)⟩, ⟨124, true, (719847/1000000)⟩, ⟨35, true, (720481/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 30, 31, 36, 38, 39, 41, 42, 44, 45, 46, 50, 52, 54, 57, 62, 64, 67, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [44, 2, 74, 75, 37, 73, 21], ⟨346, true, (26969/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [45, 3, 75, 76, 49, 35], ⟨146, false, (282407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [20, 66, 28, 30, 41, 67, 64], ⟨579, true, (28883/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [46, 66, 71, 31, 81, 3, 77], ⟨267, true, (51967/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 31, 30, 74, 76, 70, 42], ⟨478, true, (57779/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 16, 17, 75, 46, 14], ⟨57, true, (171691/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 20, 21, 70, 46, 6], ⟨247, true, (170331/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [49, 67, 68, 34, 16, 89, 87], ⟨67, true, (52159/500000)⟩⟩]
def state54 : List Endpoint := [⟨67, true, (52159/500000)⟩, ⟨247, true, (170331/1000000)⟩, ⟨57, true, (171691/1000000)⟩, ⟨478, true, (57779/500000)⟩, ⟨267, true, (51967/500000)⟩, ⟨579, true, (28883/250000)⟩, ⟨146, false, (282407/500000)⟩, ⟨346, true, (26969/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 50, [0, 19], ⟨35, true, (72081/100000)⟩⟩, ⟨.polynomial 51, [5, 24], ⟨124, true, (720181/1000000)⟩⟩, ⟨.polynomial 52, [96, 43, 10], ⟨24, true, (411311/1000000)⟩⟩, ⟨.polynomial 53, [97, 20, 41], ⟨25, true, (409483/1000000)⟩⟩, ⟨.polynomial 54, [98, 4, 8], ⟨27, true, (75313/250000)⟩⟩, ⟨.polynomial 55, [97, 46, 12], ⟨34, true, (439357/1000000)⟩⟩, ⟨.polynomial 73, [98, 6, 26], ⟨37, true, (348071/1000000)⟩⟩, ⟨.polynomial 56, [99, 95, 25], ⟨38, true, (358809/1000000)⟩⟩]
def state55 : List Endpoint := [⟨38, true, (358809/1000000)⟩, ⟨37, true, (348071/1000000)⟩, ⟨34, true, (439357/1000000)⟩, ⟨27, true, (75313/250000)⟩, ⟨25, true, (409483/1000000)⟩, ⟨24, true, (411311/1000000)⟩, ⟨124, true, (720181/1000000)⟩, ⟨35, true, (72081/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [99, 20, 79], ⟨49, true, (46887/125000)⟩⟩, ⟨.polynomial 74, [11, 49, 78], ⟨58, true, (217949/500000)⟩⟩, ⟨.polynomial 75, [11, 47, 81], ⟨249, true, (435067/1000000)⟩⟩, ⟨.polynomial 60, [49, 94, 26], ⟨125, true, (43551/100000)⟩⟩, ⟨.polynomial 61, [96, 25, 81], ⟨258, true, (184729/500000)⟩⟩, ⟨.polynomial 76, [96, 17, 35], ⟨127, true, (347939/1000000)⟩⟩, ⟨.polynomial 62, [97, 96, 24], ⟨129, true, (357273/1000000)⟩⟩, ⟨.polynomial 63, [93, 91, 20], ⟨359, true, (75383/250000)⟩⟩]
def state56 : List Endpoint := [⟨359, true, (75383/250000)⟩, ⟨129, true, (357273/1000000)⟩, ⟨127, true, (347939/1000000)⟩, ⟨258, true, (184729/500000)⟩, ⟨125, true, (43551/100000)⟩, ⟨249, true, (435067/1000000)⟩, ⟨58, true, (217949/500000)⟩, ⟨49, true, (46887/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 77, [91, 39, 35], ⟨456, true, (312039/1000000)⟩⟩, ⟨.polynomial 64, [89, 20, 85], ⟨148, true, (150779/500000)⟩⟩, ⟨.polynomial 65, [41, 89, 29], ⟨469, true, (343563/1000000)⟩⟩, ⟨.polynomial 66, [38, 88, 33], ⟨568, true, (85727/250000)⟩⟩, ⟨.polynomial 1, [19, 109, 113, 63, 82], ⟨15, true, (30449/250000)⟩⟩, ⟨.polynomial 2, [20, 109, 113, 11, 84], ⟨56, true, (2938/15625)⟩⟩, ⟨.polynomial 3, [109, 66, 107, 20, 75], ⟨234, true, (123831/1000000)⟩⟩, ⟨.polynomial 4, [21, 105, 12, 106, 75], ⟨246, true, (37567/200000)⟩⟩]
def state57 : List Endpoint := [⟨246, true, (37567/200000)⟩, ⟨234, true, (123831/1000000)⟩, ⟨56, true, (2938/15625)⟩, ⟨15, true, (30449/250000)⟩, ⟨568, true, (85727/250000)⟩, ⟨469, true, (343563/1000000)⟩, ⟨148, true, (150779/500000)⟩, ⟨456, true, (312039/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 5, [23, 104, 16, 52, 89], ⟨358, true, (14239/100000)⟩⟩, ⟨.polynomial 88, [117, 0, 17, 46, 89], ⟨368, true, (21639/125000)⟩⟩, ⟨.polynomial 67, [20, 8, 58, 106, 52], ⟨48, true, (19169/100000)⟩⟩, ⟨.polynomial 8, [4, 9, 25, 107, 53], ⟨248, true, (121223/1000000)⟩⟩, ⟨.polynomial 68, [26, 51, 4, 100, 34], ⟨247, true, (170417/1000000)⟩⟩, ⟨.polynomial 90, [25, 13, 72, 60, 93], ⟨259, true, (11919/62500)⟩⟩, ⟨.polynomial 10, [29, 100, 9, 14, 55], ⟨59, true, (120699/1000000)⟩⟩, ⟨.polynomial 69, [30, 50, 9, 109, 47], ⟨57, true, (2684/15625)⟩⟩]
def state58 : List Endpoint := [⟨57, true, (2684/15625)⟩, ⟨59, true, (120699/1000000)⟩, ⟨259, true, (11919/62500)⟩, ⟨247, true, (170417/1000000)⟩, ⟨248, true, (121223/1000000)⟩, ⟨48, true, (19169/100000)⟩, ⟨368, true, (21639/125000)⟩, ⟨358, true, (14239/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨57, true, (2684/15625)⟩, ⟨59, true, (120699/1000000)⟩, ⟨259, true, (11919/62500)⟩, ⟨247, true, (170417/1000000)⟩, ⟨248, true, (121223/1000000)⟩, ⟨48, true, (19169/100000)⟩, ⟨368, true, (21639/125000)⟩, ⟨358, true, (14239/100000)⟩, ⟨246, true, (37567/200000)⟩, ⟨234, true, (123831/1000000)⟩, ⟨56, true, (2938/15625)⟩, ⟨15, true, (30449/250000)⟩, ⟨568, true, (85727/250000)⟩, ⟨469, true, (343563/1000000)⟩, ⟨148, true, (150779/500000)⟩, ⟨456, true, (312039/1000000)⟩, ⟨359, true, (75383/250000)⟩, ⟨129, true, (357273/1000000)⟩, ⟨127, true, (347939/1000000)⟩, ⟨258, true, (184729/500000)⟩, ⟨125, true, (43551/100000)⟩, ⟨49, true, (46887/125000)⟩, ⟨38, true, (358809/1000000)⟩, ⟨37, true, (348071/1000000)⟩, ⟨34, true, (439357/1000000)⟩, ⟨27, true, (75313/250000)⟩, ⟨25, true, (409483/1000000)⟩, ⟨24, true, (411311/1000000)⟩, ⟨124, true, (720181/1000000)⟩, ⟨35, true, (72081/100000)⟩, ⟨67, true, (52159/500000)⟩, ⟨478, true, (57779/500000)⟩, ⟨267, true, (51967/500000)⟩, ⟨579, true, (28883/250000)⟩, ⟨146, false, (282407/500000)⟩, ⟨468, true, (2973/20000)⟩, ⟨356, false, (280941/500000)⟩, ⟨356, true, (61/160)⟩, ⟨146, true, (190719/500000)⟩, ⟨145, true, (69723/500000)⟩, ⟨128, true, (419417/1000000)⟩, ⟨235, true, (4339/12500)⟩, ⟨14, true, (349121/1000000)⟩, ⟨39, true, (209461/500000)⟩, ⟨256, true, (64289/500000)⟩, ⟨17, true, (163121/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 41, 48, 53, 56, 59, 62, 63, 64, 65, 70, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 13, [28, 66, 17, 39, 50], ⟨149, true, (141429/1000000)⟩⟩, ⟨.polynomial 89, [80, 0, 18, 39, 53], ⟨169, true, (171577/1000000)⟩⟩, ⟨.polynomial 70, [46, 24, 14, 94, 21, 90, 62], ⟨268, true, (32417/250000)⟩⟩, ⟨.polynomial 18, [44, 90, 77, 30, 83, 27, 60], ⟨237, true, (1009/6250)⟩⟩, ⟨.polynomial 20, [32, 88, 18, 94, 8, 90, 53], ⟨46, true, (5227/40000)⟩⟩, ⟨.polynomial 21, [19, 30, 45, 92, 9, 50, 57], ⟨78, true, (859/5000)⟩⟩, ⟨.polynomial 23, [48, 86, 74, 32, 93, 26, 59], ⟨17, true, (81717/500000)⟩⟩, ⟨.polynomial 26, [2, 24, 20, 98, 28, 86, 59], ⟨69, true, (130347/1000000)⟩⟩]
def state59 : List Endpoint := [⟨69, true, (130347/1000000)⟩, ⟨17, true, (81717/500000)⟩, ⟨78, true, (859/5000)⟩, ⟨46, true, (5227/40000)⟩, ⟨237, true, (1009/6250)⟩, ⟨268, true, (32417/250000)⟩, ⟨169, true, (171577/1000000)⟩, ⟨149, true, (141429/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [37, 86, 24, 98, 9, 90, 66], ⟨256, true, (64323/500000)⟩⟩, ⟨.polynomial 28, [25, 34, 10, 5, 52, 89, 69], ⟨279, true, (2153/12500)⟩⟩, ⟨.polynomial 81, [76, 92, 27, 47, 12, 83, 60], ⟨369, true, (98443/500000)⟩⟩, ⟨.polynomial 29, [40, 42, 18, 98, 33, 82, 66], ⟨347, true, (38343/250000)⟩⟩, ⟨.polynomial 30, [40, 45, 11, 92, 29, 83, 63], ⟨157, true, (30419/200000)⟩⟩, ⟨.polynomial 82, [89, 99, 18, 86, 35, 51, 74], ⟨168, true, (317/1600)⟩⟩, ⟨.polynomial 31, [43, 78, 21, 7, 36, 1, 69], ⟨137, true, (171049/1000000)⟩⟩, ⟨.polynomial 71, [105, 99, 12], ⟨28, true, (78917/250000)⟩⟩]
def state60 : List Endpoint := [⟨28, true, (78917/250000)⟩, ⟨137, true, (171049/1000000)⟩, ⟨168, true, (317/1600)⟩, ⟨157, true, (30419/200000)⟩, ⟨347, true, (38343/250000)⟩, ⟨369, true, (98443/500000)⟩, ⟨279, true, (2153/12500)⟩, ⟨256, true, (64323/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 36, [106, 8, 94], ⟨29, true, (316347/1000000)⟩⟩, ⟨.polynomial 83, [77, 17, 91], ⟨37, false, (300967/500000)⟩⟩, ⟨.polynomial 38, [106, 102, 24], ⟨38, true, (44889/125000)⟩⟩, ⟨.polynomial 39, [107, 11, 8], ⟨39, true, (420233/1000000)⟩⟩, ⟨.polynomial 40, [107, 13, 88], ⟨14, true, (174717/500000)⟩⟩, ⟨.polynomial 41, [21, 15, 86], ⟨58, true, (13643/31250)⟩⟩, ⟨.polynomial 42, [18, 102, 96], ⟨235, true, (4343/12500)⟩⟩, ⟨.polynomial 72, [75, 26, 91], ⟨127, false, (607503/1000000)⟩⟩]
def state61 : List Endpoint := [⟨127, false, (607503/1000000)⟩, ⟨235, true, (4343/12500)⟩, ⟨58, true, (13643/31250)⟩, ⟨14, true, (174717/500000)⟩, ⟨39, true, (420233/1000000)⟩, ⟨38, true, (44889/125000)⟩, ⟨37, false, (300967/500000)⟩, ⟨29, true, (316347/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 43, [27, 14, 91], ⟨249, true, (435657/1000000)⟩⟩, ⟨.polynomial 44, [104, 22, 11], ⟨128, true, (420793/1000000)⟩⟩, ⟨.polynomial 45, [105, 104, 24], ⟨129, true, (357577/1000000)⟩⟩, ⟨.polynomial 46, [15, 99, 94], ⟨349, true, (84843/250000)⟩⟩, ⟨.polynomial 47, [15, 93, 92], ⟨158, true, (67619/200000)⟩⟩, ⟨.polynomial 84, [44, 65], ⟨345, true, (140651/1000000)⟩⟩, ⟨.polynomial 85, [45, 64], ⟨145, true, (139757/1000000)⟩⟩, ⟨.polynomial 86, [0], ⟨134, false, (860243/1000000)⟩⟩]
def state62 : List Endpoint := [⟨134, false, (860243/1000000)⟩, ⟨145, true, (139757/1000000)⟩, ⟨345, true, (140651/1000000)⟩, ⟨158, true, (67619/200000)⟩, ⟨349, true, (84843/250000)⟩, ⟨129, true, (357577/1000000)⟩, ⟨128, true, (420793/1000000)⟩, ⟨249, true, (435657/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 87, [2], ⟨135, false, (859349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [96, 30, 117, 123, 12, 61, 47], ⟨146, true, (190813/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [97, 31, 118, 124, 121, 37, 65], ⟨467, true, (27373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [98, 32, 119, 125, 28, 53, 99], ⟨167, true, (30251/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [98, 114, 28, 126, 65, 13, 52], ⟨356, true, (47679/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [99, 115, 29, 127, 60, 33, 109], ⟨367, true, (150989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [100, 116, 30, 128, 38, 118, 71], ⟨567, true, (109737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [99, 2, 49, 127, 20, 46], ⟨368, true, (173321/1000000)⟩⟩]
def state63 : List Endpoint := [⟨368, true, (173321/1000000)⟩, ⟨567, true, (109737/1000000)⟩, ⟨367, true, (150989/1000000)⟩, ⟨356, true, (47679/125000)⟩, ⟨167, true, (30251/200000)⟩, ⟨467, true, (27373/250000)⟩, ⟨146, true, (190813/500000)⟩, ⟨135, false, (859349/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨368, true, (173321/1000000)⟩, ⟨567, true, (109737/1000000)⟩, ⟨367, true, (150989/1000000)⟩, ⟨356, true, (47679/125000)⟩, ⟨167, true, (30251/200000)⟩, ⟨467, true, (27373/250000)⟩, ⟨146, true, (190813/500000)⟩, ⟨135, false, (859349/1000000)⟩, ⟨134, false, (860243/1000000)⟩, ⟨145, true, (139757/1000000)⟩, ⟨345, true, (140651/1000000)⟩, ⟨158, true, (67619/200000)⟩, ⟨349, true, (84843/250000)⟩, ⟨129, true, (357577/1000000)⟩, ⟨128, true, (420793/1000000)⟩, ⟨249, true, (435657/1000000)⟩, ⟨127, false, (607503/1000000)⟩, ⟨235, true, (4343/12500)⟩, ⟨58, true, (13643/31250)⟩, ⟨14, true, (174717/500000)⟩, ⟨39, true, (420233/1000000)⟩, ⟨37, false, (300967/500000)⟩, ⟨29, true, (316347/1000000)⟩, ⟨28, true, (78917/250000)⟩, ⟨137, true, (171049/1000000)⟩, ⟨157, true, (30419/200000)⟩, ⟨347, true, (38343/250000)⟩, ⟨279, true, (2153/12500)⟩, ⟨256, true, (64323/500000)⟩, ⟨17, true, (81717/500000)⟩, ⟨78, true, (859/5000)⟩, ⟨46, true, (5227/40000)⟩, ⟨237, true, (1009/6250)⟩, ⟨149, true, (141429/1000000)⟩, ⟨57, true, (2684/15625)⟩, ⟨59, true, (120699/1000000)⟩, ⟨247, true, (170417/1000000)⟩, ⟨248, true, (121223/1000000)⟩, ⟨358, true, (14239/100000)⟩, ⟨246, true, (37567/200000)⟩, ⟨234, true, (123831/1000000)⟩, ⟨15, true, (30449/250000)⟩, ⟨568, true, (85727/250000)⟩, ⟨469, true, (343563/1000000)⟩, ⟨148, true, (150779/500000)⟩, ⟨359, true, (75383/250000)⟩, ⟨124, true, (720181/1000000)⟩, ⟨35, true, (72081/100000)⟩, ⟨67, true, (52159/500000)⟩, ⟨478, true, (57779/500000)⟩, ⟨267, true, (51967/500000)⟩, ⟨579, true, (28883/250000)⟩, ⟨468, true, (2973/20000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 36, 39, 40, 41, 43, 44, 47, 48, 49, 51, 52, 53, 54, 56, 68, 69, 70, 71, 72, 73, 75, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [21, 2, 48, 95, 35, 45, 51], ⟨569, true, (74531/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [67, 1, 92, 96, 48, 19], ⟨56, true, (188143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 2, 93, 97, 69, 40], ⟨356, false, (561781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [69, 3, 94, 98, 44, 85, 14], ⟨156, true, (214143/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [68, 82, 38, 98, 95, 56, 46], ⟨678, true, (140537/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [68, 80, 34, 99, 28, 42, 19], ⟨278, true, (91941/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [67, 87, 93, 38, 28, 26, 41], ⟨79, true, (189511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 85, 94, 43, 92, 50, 6], ⟨679, true, (70677/500000)⟩⟩]
def state64 : List Endpoint := [⟨679, true, (70677/500000)⟩, ⟨79, true, (189511/1000000)⟩, ⟨278, true, (91941/500000)⟩, ⟨678, true, (140537/1000000)⟩, ⟨156, true, (214143/1000000)⟩, ⟨356, false, (561781/1000000)⟩, ⟨56, true, (188143/1000000)⟩, ⟨569, true, (74531/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [67, 14, 94, 47, 21, 41], ⟨169, true, (42947/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [25, 13, 59, 95, 46, 53, 58], ⟨468, true, (14879/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [65, 1, 95, 96, 56, 25], ⟨246, true, (187931/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [66, 2, 96, 97, 51, 95, 23], ⟨346, true, (26997/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [67, 3, 97, 98, 71, 45], ⟨146, false, (282357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 88, 37, 39, 58, 89, 86], ⟨579, true, (14443/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [68, 88, 93, 40, 103, 3, 99], ⟨267, true, (2599/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 40, 39, 96, 98, 92, 59], ⟨478, true, (11557/100000)⟩⟩]
def state65 : List Endpoint := [⟨478, true, (11557/100000)⟩, ⟨267, true, (2599/25000)⟩, ⟨579, true, (14443/125000)⟩, ⟨146, false, (282357/500000)⟩, ⟨346, true, (26997/125000)⟩, ⟨246, true, (187931/1000000)⟩, ⟨468, true, (14879/100000)⟩, ⟨169, true, (42947/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 17, 18, 97, 63, 14], ⟨57, true, (171947/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 21, 22, 92, 63, 6], ⟨247, true, (21323/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [71, 89, 90, 43, 16, 111, 109], ⟨67, true, (104347/1000000)⟩⟩, ⟨.polynomial 50, [0, 20], ⟨35, true, (360467/500000)⟩⟩, ⟨.polynomial 51, [5, 25], ⟨124, true, (360151/500000)⟩⟩, ⟨.polynomial 52, [118, 52, 10], ⟨24, true, (205803/500000)⟩⟩, ⟨.polynomial 53, [119, 20, 50], ⟨25, true, (409789/1000000)⟩⟩, ⟨.polynomial 54, [120, 4, 8], ⟨27, true, (301307/1000000)⟩⟩]
def state66 : List Endpoint := [⟨27, true, (301307/1000000)⟩, ⟨25, true, (409789/1000000)⟩, ⟨24, true, (205803/500000)⟩, ⟨124, true, (360151/500000)⟩, ⟨35, true, (360467/500000)⟩, ⟨67, true, (104347/1000000)⟩, ⟨247, true, (21323/125000)⟩, ⟨57, true, (171947/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨27, true, (301307/1000000)⟩, ⟨25, true, (409789/1000000)⟩, ⟨24, true, (205803/500000)⟩, ⟨124, true, (360151/500000)⟩, ⟨35, true, (360467/500000)⟩, ⟨67, true, (104347/1000000)⟩, ⟨247, true, (21323/125000)⟩, ⟨57, true, (171947/1000000)⟩, ⟨478, true, (11557/100000)⟩, ⟨267, true, (2599/25000)⟩, ⟨579, true, (14443/125000)⟩, ⟨146, false, (282357/500000)⟩, ⟨346, true, (26997/125000)⟩, ⟨468, true, (14879/100000)⟩, ⟨169, true, (42947/250000)⟩, ⟨679, true, (70677/500000)⟩, ⟨79, true, (189511/1000000)⟩, ⟨278, true, (91941/500000)⟩, ⟨678, true, (140537/1000000)⟩, ⟨156, true, (214143/1000000)⟩, ⟨356, false, (561781/1000000)⟩, ⟨368, true, (173321/1000000)⟩, ⟨567, true, (109737/1000000)⟩, ⟨367, true, (150989/1000000)⟩, ⟨356, true, (47679/125000)⟩, ⟨167, true, (30251/200000)⟩, ⟨467, true, (27373/250000)⟩, ⟨146, true, (190813/500000)⟩, ⟨135, false, (859349/1000000)⟩, ⟨134, false, (860243/1000000)⟩, ⟨145, true, (139757/1000000)⟩, ⟨345, true, (140651/1000000)⟩, ⟨128, true, (420793/1000000)⟩, ⟨235, true, (4343/12500)⟩, ⟨14, true, (174717/500000)⟩, ⟨39, true, (420233/1000000)⟩, ⟨279, true, (2153/12500)⟩, ⟨256, true, (64323/500000)⟩, ⟨17, true, (81717/500000)⟩, ⟨78, true, (859/5000)⟩, ⟨46, true, (5227/40000)⟩, ⟨59, true, (120699/1000000)⟩, ⟨248, true, (121223/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 41, 43, 44, 51, 52, 53, 54, 55, 59, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 55, [85, 40, 12], ⟨34, true, (439651/1000000)⟩⟩, ⟨.polynomial 73, [86, 6, 24], ⟨37, true, (21771/62500)⟩⟩, ⟨.polynomial 56, [87, 83, 23], ⟨38, true, (359321/1000000)⟩⟩, ⟨.polynomial 58, [87, 19, 67], ⟨49, true, (375511/1000000)⟩⟩, ⟨.polynomial 74, [11, 43, 66], ⟨58, true, (436747/1000000)⟩⟩, ⟨.polynomial 75, [11, 41, 69], ⟨249, true, (27239/62500)⟩⟩, ⟨.polynomial 60, [43, 82, 25], ⟨125, true, (435789/1000000)⟩⟩, ⟨.polynomial 61, [84, 24, 69], ⟨258, true, (184941/500000)⟩⟩]
def state67 : List Endpoint := [⟨258, true, (184941/500000)⟩, ⟨125, true, (435789/1000000)⟩, ⟨249, true, (27239/62500)⟩, ⟨58, true, (436747/1000000)⟩, ⟨49, true, (375511/1000000)⟩, ⟨38, true, (359321/1000000)⟩, ⟨37, true, (21771/62500)⟩, ⟨34, true, (439651/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 76, [84, 17, 33], ⟨127, true, (69643/200000)⟩⟩, ⟨.polynomial 62, [85, 84, 23], ⟨129, true, (89447/250000)⟩⟩, ⟨.polynomial 63, [81, 79, 20], ⟨359, true, (37693/125000)⟩⟩, ⟨.polynomial 77, [79, 37, 33], ⟨456, true, (312229/1000000)⟩⟩, ⟨.polynomial 64, [77, 20, 73], ⟨148, true, (30157/100000)⟩⟩, ⟨.polynomial 65, [39, 77, 28], ⟨469, true, (171923/500000)⟩⟩, ⟨.polynomial 66, [36, 76, 32], ⟨568, true, (171637/500000)⟩⟩, ⟨.polynomial 1, [19, 97, 101, 56, 70], ⟨15, true, (30473/250000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (30473/250000)⟩, ⟨568, true, (171637/500000)⟩, ⟨469, true, (171923/500000)⟩, ⟨148, true, (30157/100000)⟩, ⟨456, true, (312229/1000000)⟩, ⟨359, true, (37693/125000)⟩, ⟨129, true, (89447/250000)⟩, ⟨127, true, (69643/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 2, [20, 97, 101, 11, 72], ⟨56, true, (188191/1000000)⟩⟩, ⟨.polynomial 3, [97, 59, 95, 20, 63], ⟨234, true, (123931/1000000)⟩⟩, ⟨.polynomial 4, [21, 93, 12, 94, 63], ⟨246, true, (93989/500000)⟩⟩, ⟨.polynomial 5, [23, 92, 16, 50, 77], ⟨358, true, (142627/1000000)⟩⟩, ⟨.polynomial 88, [105, 0, 17, 44, 77], ⟨368, true, (86719/500000)⟩⟩, ⟨.polynomial 67, [20, 8, 55, 94, 50], ⟨48, true, (95951/500000)⟩⟩, ⟨.polynomial 8, [4, 9, 25, 95, 51], ⟨248, true, (30329/250000)⟩⟩, ⟨.polynomial 68, [26, 49, 4, 88, 34], ⟨247, true, (21327/125000)⟩⟩]
def state69 : List Endpoint := [⟨247, true, (21327/125000)⟩, ⟨248, true, (30329/250000)⟩, ⟨48, true, (95951/500000)⟩, ⟨368, true, (86719/500000)⟩, ⟨358, true, (142627/1000000)⟩, ⟨246, true, (93989/500000)⟩, ⟨234, true, (123931/1000000)⟩, ⟨56, true, (188191/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 90, [25, 13, 65, 57, 81], ⟨259, true, (190957/1000000)⟩⟩, ⟨.polynomial 10, [29, 88, 9, 14, 53], ⟨59, true, (15099/125000)⟩⟩, ⟨.polynomial 69, [30, 48, 9, 97, 46], ⟨57, true, (171979/1000000)⟩⟩, ⟨.polynomial 13, [30, 90, 17, 57, 74], ⟨149, true, (28333/200000)⟩⟩, ⟨.polynomial 89, [104, 0, 18, 55, 77], ⟨169, true, (34381/200000)⟩⟩, ⟨.polynomial 70, [66, 26, 14, 118, 21, 114, 86], ⟨268, true, (129857/1000000)⟩⟩, ⟨.polynomial 18, [63, 114, 101, 32, 107, 29, 84], ⟨237, true, (161563/1000000)⟩⟩, ⟨.polynomial 20, [34, 112, 18, 118, 8, 114, 77], ⟨46, true, (130701/1000000)⟩⟩]
def state70 : List Endpoint := [⟨46, true, (130701/1000000)⟩, ⟨237, true, (161563/1000000)⟩, ⟨268, true, (129857/1000000)⟩, ⟨169, true, (34381/200000)⟩, ⟨149, true, (28333/200000)⟩, ⟨57, true, (171979/1000000)⟩, ⟨59, true, (15099/125000)⟩, ⟨259, true, (190957/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 21, [19, 32, 64, 116, 9, 70, 81], ⟨78, true, (2688/15625)⟩⟩, ⟨.polynomial 23, [67, 110, 98, 34, 117, 26, 83], ⟨17, true, (163557/1000000)⟩⟩, ⟨.polynomial 26, [2, 24, 20, 122, 30, 110, 83], ⟨69, true, (130509/1000000)⟩⟩, ⟨.polynomial 27, [39, 110, 24, 122, 9, 114, 90], ⟨256, true, (128671/1000000)⟩⟩, ⟨.polynomial 28, [25, 36, 10, 5, 71, 113, 93], ⟨279, true, (86219/500000)⟩⟩, ⟨.polynomial 81, [100, 116, 27, 61, 12, 107, 84], ⟨369, true, (197231/1000000)⟩⟩, ⟨.polynomial 29, [42, 46, 18, 122, 35, 106, 90], ⟨347, true, (153481/1000000)⟩⟩, ⟨.polynomial 30, [42, 49, 11, 116, 29, 107, 87], ⟨157, true, (38051/250000)⟩⟩]
def state71 : List Endpoint := [⟨157, true, (38051/250000)⟩, ⟨347, true, (153481/1000000)⟩, ⟨369, true, (197231/1000000)⟩, ⟨279, true, (86219/500000)⟩, ⟨256, true, (128671/1000000)⟩, ⟨69, true, (130509/1000000)⟩, ⟨17, true, (163557/1000000)⟩, ⟨78, true, (2688/15625)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨157, true, (38051/250000)⟩, ⟨347, true, (153481/1000000)⟩, ⟨369, true, (197231/1000000)⟩, ⟨279, true, (86219/500000)⟩, ⟨256, true, (128671/1000000)⟩, ⟨69, true, (130509/1000000)⟩, ⟨17, true, (163557/1000000)⟩, ⟨78, true, (2688/15625)⟩, ⟨46, true, (130701/1000000)⟩, ⟨237, true, (161563/1000000)⟩, ⟨268, true, (129857/1000000)⟩, ⟨169, true, (34381/200000)⟩, ⟨149, true, (28333/200000)⟩, ⟨57, true, (171979/1000000)⟩, ⟨59, true, (15099/125000)⟩, ⟨247, true, (21327/125000)⟩, ⟨248, true, (30329/250000)⟩, ⟨48, true, (95951/500000)⟩, ⟨368, true, (86719/500000)⟩, ⟨358, true, (142627/1000000)⟩, ⟨246, true, (93989/500000)⟩, ⟨234, true, (123931/1000000)⟩, ⟨56, true, (188191/1000000)⟩, ⟨15, true, (30473/250000)⟩, ⟨568, true, (171637/500000)⟩, ⟨469, true, (171923/500000)⟩, ⟨148, true, (30157/100000)⟩, ⟨456, true, (312229/1000000)⟩, ⟨359, true, (37693/125000)⟩, ⟨127, true, (69643/200000)⟩, ⟨38, true, (359321/1000000)⟩, ⟨37, true, (21771/62500)⟩, ⟨124, true, (360151/500000)⟩, ⟨35, true, (360467/500000)⟩, ⟨67, true, (104347/1000000)⟩, ⟨478, true, (11557/100000)⟩, ⟨267, true, (2599/25000)⟩, ⟨579, true, (14443/125000)⟩, ⟨146, false, (282357/500000)⟩, ⟨468, true, (14879/100000)⟩, ⟨356, false, (561781/1000000)⟩, ⟨146, true, (190813/500000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 37, 38, 43, 44, 45, 48, 49, 50, 51, 53, 60, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 82, [72, 82, 17, 69, 30, 41, 57], ⟨168, true, (49617/250000)⟩⟩, ⟨.polynomial 31, [34, 61, 20, 7, 31, 1, 52], ⟨137, true, (171267/1000000)⟩⟩, ⟨.polynomial 71, [88, 82, 12], ⟨28, true, (315857/1000000)⟩⟩, ⟨.polynomial 36, [89, 8, 77], ⟨29, true, (316509/1000000)⟩⟩, ⟨.polynomial 83, [60, 17, 74], ⟨37, false, (601731/1000000)⟩⟩, ⟨.polynomial 38, [89, 85, 23], ⟨38, true, (179719/500000)⟩⟩, ⟨.polynomial 39, [90, 11, 8], ⟨39, true, (21037/50000)⟩⟩, ⟨.polynomial 40, [90, 13, 71], ⟨14, true, (349557/1000000)⟩⟩]
def state72 : List Endpoint := [⟨14, true, (349557/1000000)⟩, ⟨39, true, (21037/50000)⟩, ⟨38, true, (179719/500000)⟩, ⟨37, false, (601731/1000000)⟩, ⟨29, true, (316509/1000000)⟩, ⟨28, true, (315857/1000000)⟩, ⟨137, true, (171267/1000000)⟩, ⟨168, true, (49617/250000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 41, [21, 15, 69], ⟨58, true, (437011/1000000)⟩⟩, ⟨.polynomial 42, [18, 85, 79], ⟨235, true, (347563/1000000)⟩⟩, ⟨.polynomial 72, [58, 25, 74], ⟨127, false, (75913/125000)⟩⟩, ⟨.polynomial 43, [26, 14, 74], ⟨249, true, (218027/500000)⟩⟩, ⟨.polynomial 44, [87, 22, 11], ⟨128, true, (16853/40000)⟩⟩, ⟨.polynomial 45, [88, 87, 24], ⟨129, true, (71581/200000)⟩⟩, ⟨.polynomial 46, [15, 82, 77], ⟨349, true, (339481/1000000)⟩⟩, ⟨.polynomial 47, [15, 76, 75], ⟨158, true, (84551/250000)⟩⟩]
def state73 : List Endpoint := [⟨158, true, (84551/250000)⟩, ⟨349, true, (339481/1000000)⟩, ⟨129, true, (71581/200000)⟩, ⟨128, true, (16853/40000)⟩, ⟨249, true, (218027/500000)⟩, ⟨127, false, (75913/125000)⟩, ⟨235, true, (347563/1000000)⟩, ⟨58, true, (437011/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 84, [43, 56], ⟨345, true, (4399/31250)⟩⟩, ⟨.polynomial 85, [44, 55], ⟨145, true, (139873/1000000)⟩⟩, ⟨.polynomial 86, [0], ⟨134, false, (860127/1000000)⟩⟩, ⟨.polynomial 87, [2], ⟨135, false, (26851/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 30, 100, 106, 12, 52, 46], ⟨146, true, (190849/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 31, 101, 107, 104, 36, 56], ⟨467, true, (54763/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 32, 102, 108, 28, 51, 82], ⟨167, true, (151353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 97, 28, 109, 56, 13, 51], ⟨356, true, (190751/500000)⟩⟩]
def state74 : List Endpoint := [⟨356, true, (190751/500000)⟩, ⟨167, true, (151353/1000000)⟩, ⟨467, true, (54763/500000)⟩, ⟨146, true, (190849/500000)⟩, ⟨135, false, (26851/31250)⟩, ⟨134, false, (860127/1000000)⟩, ⟨145, true, (139873/1000000)⟩, ⟨345, true, (4399/31250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 98, 29, 110, 55, 33, 92], ⟨367, true, (151081/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 99, 30, 111, 38, 101, 62], ⟨567, true, (27443/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [82, 2, 48, 110, 20, 45], ⟨368, true, (86759/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [22, 2, 61, 111, 41, 55, 64], ⟨569, true, (37279/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [83, 1, 108, 112, 61, 19], ⟨56, true, (94117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [84, 2, 109, 113, 85, 48], ⟨356, false, (561743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [85, 3, 110, 114, 53, 101, 14], ⟨156, true, (107113/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [84, 98, 44, 114, 111, 70, 55], ⟨678, true, (140637/1000000)⟩⟩]
def state75 : List Endpoint := [⟨678, true, (140637/1000000)⟩, ⟨156, true, (107113/500000)⟩, ⟨356, false, (561743/1000000)⟩, ⟨56, true, (94117/500000)⟩, ⟨569, true, (37279/250000)⟩, ⟨368, true, (86759/500000)⟩, ⟨567, true, (27443/250000)⟩, ⟨367, true, (151081/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [84, 96, 38, 115, 29, 48, 19], ⟨278, true, (184043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [83, 103, 109, 42, 29, 26, 47], ⟨79, true, (189671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [83, 101, 110, 49, 108, 59, 6], ⟨679, true, (70711/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [83, 14, 110, 55, 21, 47], ⟨169, true, (85993/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [25, 13, 72, 111, 52, 62, 71], ⟨468, true, (74421/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [81, 1, 111, 112, 69, 25], ⟨246, true, (37603/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [82, 2, 112, 113, 59, 111, 23], ⟨346, true, (216061/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [83, 3, 113, 114, 87, 51], ⟨146, false, (22587/40000)⟩⟩]
def state76 : List Endpoint := [⟨146, false, (22587/40000)⟩, ⟨346, true, (216061/1000000)⟩, ⟨246, true, (37603/200000)⟩, ⟨468, true, (74421/500000)⟩, ⟨169, true, (85993/500000)⟩, ⟨679, true, (70711/500000)⟩, ⟨79, true, (189671/1000000)⟩, ⟨278, true, (184043/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨146, false, (22587/40000)⟩, ⟨346, true, (216061/1000000)⟩, ⟨246, true, (37603/200000)⟩, ⟨468, true, (74421/500000)⟩, ⟨169, true, (85993/500000)⟩, ⟨679, true, (70711/500000)⟩, ⟨79, true, (189671/1000000)⟩, ⟨278, true, (184043/1000000)⟩, ⟨678, true, (140637/1000000)⟩, ⟨156, true, (107113/500000)⟩, ⟨356, false, (561743/1000000)⟩, ⟨56, true, (94117/500000)⟩, ⟨368, true, (86759/500000)⟩, ⟨567, true, (27443/250000)⟩, ⟨367, true, (151081/1000000)⟩, ⟨356, true, (190751/500000)⟩, ⟨167, true, (151353/1000000)⟩, ⟨467, true, (54763/500000)⟩, ⟨146, true, (190849/500000)⟩, ⟨135, false, (26851/31250)⟩, ⟨134, false, (860127/1000000)⟩, ⟨145, true, (139873/1000000)⟩, ⟨345, true, (4399/31250)⟩, ⟨128, true, (16853/40000)⟩, ⟨235, true, (347563/1000000)⟩, ⟨14, true, (349557/1000000)⟩, ⟨39, true, (21037/50000)⟩, ⟨137, true, (171267/1000000)⟩, ⟨157, true, (38051/250000)⟩, ⟨347, true, (153481/1000000)⟩, ⟨279, true, (86219/500000)⟩, ⟨256, true, (128671/1000000)⟩, ⟨17, true, (163557/1000000)⟩, ⟨78, true, (2688/15625)⟩, ⟨46, true, (130701/1000000)⟩, ⟨59, true, (15099/125000)⟩, ⟨248, true, (30329/250000)⟩, ⟨148, true, (30157/100000)⟩, ⟨359, true, (37693/125000)⟩, ⟨124, true, (360151/500000)⟩, ⟨35, true, (360467/500000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 30, 32, 33, 38, 40, 41, 43, 44, 46, 47, 48, 54, 56, 66, 68, 72, 73, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [20, 63, 27, 29, 38, 64, 61], ⟨579, true, (28887/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [43, 63, 68, 30, 78, 3, 74], ⟨267, true, (10397/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 30, 29, 71, 73, 67, 39], ⟨478, true, (57787/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 16, 17, 72, 43, 14], ⟨57, true, (172043/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 20, 21, 67, 43, 6], ⟨247, true, (170677/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [46, 64, 65, 33, 16, 86, 84], ⟨67, true, (104357/1000000)⟩⟩, ⟨.polynomial 50, [0, 19], ⟨35, true, (720979/1000000)⟩⟩, ⟨.polynomial 51, [5, 24], ⟨124, true, (360173/500000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (360173/500000)⟩, ⟨35, true, (720979/1000000)⟩, ⟨67, true, (104357/1000000)⟩, ⟨247, true, (170677/1000000)⟩, ⟨57, true, (172043/1000000)⟩, ⟨478, true, (57787/500000)⟩, ⟨267, true, (10397/100000)⟩, ⟨579, true, (28887/250000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 52, [93, 42, 10], ⟨24, true, (102929/250000)⟩⟩, ⟨.polynomial 53, [94, 20, 40], ⟨25, true, (81981/200000)⟩⟩, ⟨.polynomial 54, [95, 4, 8], ⟨27, true, (301327/1000000)⟩⟩, ⟨.polynomial 55, [94, 45, 12], ⟨34, true, (219881/500000)⟩⟩, ⟨.polynomial 73, [95, 6, 26], ⟨37, true, (174219/500000)⟩⟩, ⟨.polynomial 56, [96, 92, 25], ⟨38, true, (179759/500000)⟩⟩, ⟨.polynomial 58, [96, 20, 76], ⟨49, true, (375671/1000000)⟩⟩, ⟨.polynomial 74, [11, 48, 75], ⟨58, true, (17483/40000)⟩⟩]
def state78 : List Endpoint := [⟨58, true, (17483/40000)⟩, ⟨49, true, (375671/1000000)⟩, ⟨38, true, (179759/500000)⟩, ⟨37, true, (174219/500000)⟩, ⟨34, true, (219881/500000)⟩, ⟨27, true, (301327/1000000)⟩, ⟨25, true, (81981/200000)⟩, ⟨24, true, (102929/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 75, [11, 46, 78], ⟨249, true, (87223/200000)⟩⟩, ⟨.polynomial 60, [48, 91, 26], ⟨125, true, (435897/1000000)⟩⟩, ⟨.polynomial 61, [93, 25, 78], ⟨258, true, (370043/1000000)⟩⟩, ⟨.polynomial 76, [93, 17, 35], ⟨127, true, (348323/1000000)⟩⟩, ⟨.polynomial 62, [94, 93, 24], ⟨129, true, (178993/500000)⟩⟩, ⟨.polynomial 63, [90, 88, 20], ⟨359, true, (75387/250000)⟩⟩, ⟨.polynomial 77, [88, 39, 35], ⟨456, true, (156149/500000)⟩⟩, ⟨.polynomial 64, [86, 20, 82], ⟨148, true, (150787/500000)⟩⟩]
def state79 : List Endpoint := [⟨148, true, (150787/500000)⟩, ⟨456, true, (156149/500000)⟩, ⟨359, true, (75387/250000)⟩, ⟨129, true, (178993/500000)⟩, ⟨127, true, (348323/1000000)⟩, ⟨258, true, (370043/1000000)⟩, ⟨125, true, (435897/1000000)⟩, ⟨249, true, (87223/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 65, [41, 86, 29], ⟨469, true, (85987/250000)⟩⟩, ⟨.polynomial 66, [38, 85, 33], ⟨568, true, (343409/1000000)⟩⟩, ⟨.polynomial 1, [19, 106, 110, 61, 79], ⟨15, true, (15241/125000)⟩⟩, ⟨.polynomial 2, [20, 106, 110, 11, 81], ⟨56, true, (188251/1000000)⟩⟩, ⟨.polynomial 3, [106, 64, 104, 20, 72], ⟨234, true, (1937/15625)⟩⟩, ⟨.polynomial 4, [21, 102, 12, 103, 72], ⟨246, true, (2938/15625)⟩⟩, ⟨.polynomial 5, [23, 101, 16, 52, 86], ⟨358, true, (142717/1000000)⟩⟩, ⟨.polynomial 88, [114, 0, 17, 46, 86], ⟨368, true, (173563/1000000)⟩⟩]
def state80 : List Endpoint := [⟨368, true, (173563/1000000)⟩, ⟨358, true, (142717/1000000)⟩, ⟨246, true, (2938/15625)⟩, ⟨234, true, (1937/15625)⟩, ⟨56, true, (188251/1000000)⟩, ⟨15, true, (15241/125000)⟩, ⟨568, true, (343409/1000000)⟩, ⟨469, true, (85987/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 67, [20, 8, 57, 103, 52], ⟨48, true, (95991/500000)⟩⟩, ⟨.polynomial 8, [4, 9, 25, 104, 53], ⟨248, true, (121351/1000000)⟩⟩, ⟨.polynomial 68, [26, 51, 4, 97, 34], ⟨247, true, (2667/15625)⟩⟩, ⟨.polynomial 90, [25, 13, 70, 59, 90], ⟨259, true, (95527/500000)⟩⟩, ⟨.polynomial 10, [29, 97, 9, 14, 55], ⟨59, true, (60413/500000)⟩⟩, ⟨.polynomial 69, [30, 50, 9, 106, 47], ⟨57, true, (86027/500000)⟩⟩, ⟨.polynomial 13, [30, 99, 17, 59, 83], ⟨149, true, (141753/1000000)⟩⟩, ⟨.polynomial 89, [113, 0, 18, 57, 86], ⟨169, true, (172031/1000000)⟩⟩]
def state81 : List Endpoint := [⟨169, true, (172031/1000000)⟩, ⟨149, true, (141753/1000000)⟩, ⟨57, true, (86027/500000)⟩, ⟨59, true, (60413/500000)⟩, ⟨259, true, (95527/500000)⟩, ⟨247, true, (2667/15625)⟩, ⟨248, true, (121351/1000000)⟩, ⟨48, true, (95991/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨169, true, (172031/1000000)⟩, ⟨149, true, (141753/1000000)⟩, ⟨57, true, (86027/500000)⟩, ⟨59, true, (60413/500000)⟩, ⟨259, true, (95527/500000)⟩, ⟨247, true, (2667/15625)⟩, ⟨248, true, (121351/1000000)⟩, ⟨48, true, (95991/500000)⟩, ⟨368, true, (173563/1000000)⟩, ⟨358, true, (142717/1000000)⟩, ⟨246, true, (2938/15625)⟩, ⟨234, true, (1937/15625)⟩, ⟨56, true, (188251/1000000)⟩, ⟨15, true, (15241/125000)⟩, ⟨568, true, (343409/1000000)⟩, ⟨469, true, (85987/250000)⟩, ⟨148, true, (150787/500000)⟩, ⟨456, true, (156149/500000)⟩, ⟨359, true, (75387/250000)⟩, ⟨129, true, (178993/500000)⟩, ⟨127, true, (348323/1000000)⟩, ⟨258, true, (370043/1000000)⟩, ⟨125, true, (435897/1000000)⟩, ⟨49, true, (375671/1000000)⟩, ⟨38, true, (179759/500000)⟩, ⟨37, true, (174219/500000)⟩, ⟨34, true, (219881/500000)⟩, ⟨27, true, (301327/1000000)⟩, ⟨25, true, (81981/200000)⟩, ⟨24, true, (102929/250000)⟩, ⟨124, true, (360173/500000)⟩, ⟨35, true, (720979/1000000)⟩, ⟨67, true, (104357/1000000)⟩, ⟨478, true, (57787/500000)⟩, ⟨579, true, (28887/250000)⟩, ⟨146, false, (22587/40000)⟩, ⟨468, true, (74421/500000)⟩, ⟨356, false, (561743/1000000)⟩, ⟨356, true, (190751/500000)⟩, ⟨146, true, (190849/500000)⟩, ⟨128, true, (16853/40000)⟩, ⟨235, true, (347563/1000000)⟩, ⟨14, true, (349557/1000000)⟩, ⟨39, true, (21037/50000)⟩, ⟨256, true, (128671/1000000)⟩, ⟨17, true, (163557/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 39, 40, 43, 50, 55, 58, 63, 64, 65, 66, 71, 72, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 70, [44, 24, 14, 92, 21, 88, 60], ⟨268, true, (16241/125000)⟩⟩, ⟨.polynomial 18, [42, 88, 75, 30, 81, 27, 58], ⟨237, true, (161609/1000000)⟩⟩, ⟨.polynomial 20, [32, 86, 18, 92, 8, 88, 51], ⟨46, true, (130711/1000000)⟩⟩, ⟨.polynomial 21, [19, 30, 43, 90, 9, 48, 55], ⟨78, true, (4303/25000)⟩⟩, ⟨.polynomial 23, [46, 84, 72, 32, 91, 26, 57], ⟨17, true, (40901/250000)⟩⟩, ⟨.polynomial 26, [2, 24, 20, 96, 28, 84, 57], ⟨69, true, (130571/1000000)⟩⟩, ⟨.polynomial 27, [37, 84, 24, 96, 9, 88, 64], ⟨256, true, (128681/1000000)⟩⟩, ⟨.polynomial 28, [25, 34, 10, 5, 50, 87, 67], ⟨279, true, (86257/500000)⟩⟩]
def state82 : List Endpoint := [⟨279, true, (86257/500000)⟩, ⟨256, true, (128681/1000000)⟩, ⟨69, true, (130571/1000000)⟩, ⟨17, true, (40901/250000)⟩, ⟨78, true, (4303/25000)⟩, ⟨46, true, (130711/1000000)⟩, ⟨237, true, (161609/1000000)⟩, ⟨268, true, (16241/125000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 81, [74, 90, 27, 46, 12, 81, 58], ⟨369, true, (49341/250000)⟩⟩, ⟨.polynomial 29, [40, 42, 18, 96, 33, 80, 64], ⟨347, true, (76761/500000)⟩⟩, ⟨.polynomial 30, [40, 44, 11, 90, 29, 81, 61], ⟨157, true, (38061/250000)⟩⟩, ⟨.polynomial 82, [87, 97, 18, 84, 35, 50, 72], ⟨168, true, (198599/1000000)⟩⟩, ⟨.polynomial 31, [43, 76, 21, 7, 36, 1, 67], ⟨137, true, (3427/20000)⟩⟩, ⟨.polynomial 71, [103, 97, 12], ⟨28, true, (39491/125000)⟩⟩, ⟨.polynomial 36, [104, 8, 92], ⟨29, true, (316571/1000000)⟩⟩, ⟨.polynomial 83, [75, 17, 89], ⟨37, false, (75207/125000)⟩⟩]
def state83 : List Endpoint := [⟨37, false, (75207/125000)⟩, ⟨29, true, (316571/1000000)⟩, ⟨28, true, (39491/125000)⟩, ⟨137, true, (3427/20000)⟩, ⟨168, true, (198599/1000000)⟩, ⟨157, true, (38061/250000)⟩, ⟨347, true, (76761/500000)⟩, ⟨369, true, (49341/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 38, [104, 100, 24], ⟨38, true, (359563/1000000)⟩⟩, ⟨.polynomial 39, [105, 11, 8], ⟨39, true, (84187/200000)⟩⟩, ⟨.polynomial 40, [105, 13, 86], ⟨14, true, (87401/250000)⟩⟩, ⟨.polynomial 41, [21, 15, 84], ⟨58, true, (218587/500000)⟩⟩, ⟨.polynomial 42, [18, 100, 94], ⟨235, true, (347609/1000000)⟩⟩, ⟨.polynomial 43, [26, 13, 88], ⟨249, true, (218101/500000)⟩⟩, ⟨.polynomial 44, [101, 21, 10], ⟨128, true, (421527/1000000)⟩⟩, ⟨.polynomial 45, [102, 101, 23], ⟨129, true, (358031/1000000)⟩⟩]
def state84 : List Endpoint := [⟨129, true, (358031/1000000)⟩, ⟨128, true, (421527/1000000)⟩, ⟨249, true, (218101/500000)⟩, ⟨235, true, (347609/1000000)⟩, ⟨58, true, (218587/500000)⟩, ⟨14, true, (87401/250000)⟩, ⟨39, true, (84187/200000)⟩, ⟨38, true, (359563/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 46, [14, 96, 91], ⟨349, true, (169761/500000)⟩⟩, ⟨.polynomial 47, [14, 90, 89], ⟨158, true, (84561/250000)⟩⟩, ⟨.polynomial 84, [43, 63], ⟨345, true, (14081/100000)⟩⟩, ⟨.polynomial 85, [44, 62], ⟨145, true, (27983/200000)⟩⟩, ⟨.polynomial 86, [0], ⟨134, false, (172017/200000)⟩⟩, ⟨.polynomial 87, [2], ⟨135, false, (85919/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [93, 29, 114, 120, 11, 60, 46], ⟨146, true, (15269/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [94, 30, 115, 121, 118, 36, 64], ⟨467, true, (109539/1000000)⟩⟩]
def state85 : List Endpoint := [⟨467, true, (109539/1000000)⟩, ⟨146, true, (15269/40000)⟩, ⟨135, false, (85919/100000)⟩, ⟨134, false, (172017/200000)⟩, ⟨145, true, (27983/200000)⟩, ⟨345, true, (14081/100000)⟩, ⟨158, true, (84561/250000)⟩, ⟨349, true, (169761/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 31, 116, 122, 27, 52, 96], ⟨167, true, (15139/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [95, 111, 27, 123, 64, 12, 51], ⟨356, true, (381527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [96, 112, 28, 124, 59, 32, 106], ⟨367, true, (37779/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [97, 113, 29, 125, 37, 115, 69], ⟨567, true, (21957/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [96, 2, 48, 124, 19, 45], ⟨368, true, (86797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [21, 2, 69, 125, 40, 55, 71], ⟨569, true, (29827/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [97, 1, 122, 126, 69, 18], ⟨56, true, (188267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [98, 2, 123, 127, 99, 48], ⟨356, false, (8777/15625)⟩⟩]
def state86 : List Endpoint := [⟨356, false, (8777/15625)⟩, ⟨56, true, (188267/1000000)⟩, ⟨569, true, (29827/200000)⟩, ⟨368, true, (86797/500000)⟩, ⟨567, true, (21957/200000)⟩, ⟨367, true, (37779/250000)⟩, ⟨356, true, (381527/1000000)⟩, ⟨167, true, (15139/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨356, false, (8777/15625)⟩, ⟨56, true, (188267/1000000)⟩, ⟨569, true, (29827/200000)⟩, ⟨368, true, (86797/500000)⟩, ⟨567, true, (21957/200000)⟩, ⟨367, true, (37779/250000)⟩, ⟨356, true, (381527/1000000)⟩, ⟨167, true, (15139/100000)⟩, ⟨467, true, (109539/1000000)⟩, ⟨146, true, (15269/40000)⟩, ⟨135, false, (85919/100000)⟩, ⟨134, false, (172017/200000)⟩, ⟨145, true, (27983/200000)⟩, ⟨345, true, (14081/100000)⟩, ⟨158, true, (84561/250000)⟩, ⟨349, true, (169761/500000)⟩, ⟨129, true, (358031/1000000)⟩, ⟨128, true, (421527/1000000)⟩, ⟨249, true, (218101/500000)⟩, ⟨235, true, (347609/1000000)⟩, ⟨14, true, (87401/250000)⟩, ⟨39, true, (84187/200000)⟩, ⟨29, true, (316571/1000000)⟩, ⟨28, true, (39491/125000)⟩, ⟨137, true, (3427/20000)⟩, ⟨157, true, (38061/250000)⟩, ⟨347, true, (76761/500000)⟩, ⟨279, true, (86257/500000)⟩, ⟨256, true, (128681/1000000)⟩, ⟨17, true, (40901/250000)⟩, ⟨78, true, (4303/25000)⟩, ⟨46, true, (130711/1000000)⟩, ⟨237, true, (161609/1000000)⟩, ⟨149, true, (141753/1000000)⟩, ⟨57, true, (86027/500000)⟩, ⟨59, true, (60413/500000)⟩, ⟨247, true, (2667/15625)⟩, ⟨248, true, (121351/1000000)⟩, ⟨246, true, (2938/15625)⟩, ⟨234, true, (1937/15625)⟩, ⟨15, true, (15241/125000)⟩, ⟨568, true, (343409/1000000)⟩, ⟨469, true, (85987/250000)⟩, ⟨148, true, (150787/500000)⟩, ⟨359, true, (75387/250000)⟩, ⟨124, true, (360173/500000)⟩, ⟨35, true, (720979/1000000)⟩, ⟨468, true, (74421/500000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 29, 30, 32, 33, 35, 36, 37, 38, 41, 42, 43, 45, 46, 50, 51, 53, 54, 55, 56, 58, 70, 71, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [61, 3, 85, 89, 40, 76, 14], ⟨156, true, (13391/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [60, 74, 35, 89, 86, 48, 42], ⟨678, true, (5627/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [60, 72, 31, 90, 25, 39, 19], ⟨278, true, (23013/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [59, 78, 84, 35, 25, 24, 38], ⟨79, true, (189731/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 77, 85, 40, 83, 46, 6], ⟨679, true, (141447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [59, 14, 85, 43, 21, 38], ⟨169, true, (86031/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [56, 0, 85, 86, 51, 24], ⟨246, true, (94023/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [57, 1, 86, 87, 46, 85, 22], ⟨346, true, (216093/1000000)⟩⟩]
def state87 : List Endpoint := [⟨346, true, (216093/1000000)⟩, ⟨246, true, (94023/500000)⟩, ⟨169, true, (86031/500000)⟩, ⟨679, true, (141447/1000000)⟩, ⟨79, true, (189731/1000000)⟩, ⟨278, true, (23013/125000)⟩, ⟨678, true, (5627/40000)⟩, ⟨156, true, (13391/62500)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [58, 2, 87, 88, 62, 41], ⟨146, false, (564661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [20, 79, 33, 35, 53, 80, 77], ⟨579, true, (2311/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [59, 79, 84, 36, 93, 3, 89], ⟨267, true, (103973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 36, 35, 86, 88, 83, 54], ⟨478, true, (14447/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 16, 17, 87, 58, 13], ⟨57, true, (86039/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 20, 21, 83, 58, 6], ⟨247, true, (170711/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 80, 81, 39, 15, 101, 99], ⟨67, true, (104361/1000000)⟩⟩, ⟨.polynomial 50, [0, 19], ⟨35, true, (180249/250000)⟩⟩]
def state88 : List Endpoint := [⟨35, true, (180249/250000)⟩, ⟨67, true, (104361/1000000)⟩, ⟨247, true, (170711/1000000)⟩, ⟨57, true, (86039/500000)⟩, ⟨478, true, (14447/125000)⟩, ⟨267, true, (103973/1000000)⟩, ⟨579, true, (2311/20000)⟩, ⟨146, false, (564661/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 51, [5, 24], ⟨124, true, (360181/500000)⟩⟩, ⟨.polynomial 52, [108, 48, 10], ⟨24, true, (411757/1000000)⟩⟩, ⟨.polynomial 53, [109, 19, 46], ⟨25, true, (102487/250000)⟩⟩, ⟨.polynomial 54, [110, 4, 8], ⟨27, true, (150667/500000)⟩⟩, ⟨.polynomial 55, [109, 51, 12], ⟨34, true, (109951/250000)⟩⟩, ⟨.polynomial 73, [110, 6, 26], ⟨37, true, (348477/1000000)⟩⟩, ⟨.polynomial 56, [111, 107, 25], ⟨38, true, (179797/500000)⟩⟩, ⟨.polynomial 58, [111, 19, 92], ⟨49, true, (375731/1000000)⟩⟩]
def state89 : List Endpoint := [⟨49, true, (375731/1000000)⟩, ⟨38, true, (179797/500000)⟩, ⟨37, true, (348477/1000000)⟩, ⟨34, true, (109951/250000)⟩, ⟨27, true, (150667/500000)⟩, ⟨25, true, (102487/250000)⟩, ⟨24, true, (411757/1000000)⟩, ⟨124, true, (360181/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨49, true, (375731/1000000)⟩, ⟨38, true, (179797/500000)⟩, ⟨37, true, (348477/1000000)⟩, ⟨34, true, (109951/250000)⟩, ⟨27, true, (150667/500000)⟩, ⟨25, true, (102487/250000)⟩, ⟨24, true, (411757/1000000)⟩, ⟨124, true, (360181/500000)⟩, ⟨35, true, (180249/250000)⟩, ⟨247, true, (170711/1000000)⟩, ⟨57, true, (86039/500000)⟩, ⟨478, true, (14447/125000)⟩, ⟨267, true, (103973/1000000)⟩, ⟨579, true, (2311/20000)⟩, ⟨146, false, (564661/1000000)⟩, ⟨169, true, (86031/500000)⟩, ⟨679, true, (141447/1000000)⟩, ⟨278, true, (23013/125000)⟩, ⟨678, true, (5627/40000)⟩, ⟨156, true, (13391/62500)⟩, ⟨356, false, (8777/15625)⟩, ⟨567, true, (21957/200000)⟩, ⟨356, true, (381527/1000000)⟩, ⟨167, true, (15139/100000)⟩, ⟨467, true, (109539/1000000)⟩, ⟨146, true, (15269/40000)⟩, ⟨135, false, (85919/100000)⟩, ⟨134, false, (172017/200000)⟩, ⟨145, true, (27983/200000)⟩, ⟨345, true, (14081/100000)⟩, ⟨128, true, (421527/1000000)⟩, ⟨235, true, (347609/1000000)⟩, ⟨14, true, (87401/250000)⟩, ⟨39, true, (84187/200000)⟩, ⟨279, true, (86257/500000)⟩, ⟨256, true, (128681/1000000)⟩, ⟨17, true, (40901/250000)⟩, ⟨78, true, (4303/25000)⟩, ⟨59, true, (60413/500000)⟩, ⟨248, true, (121351/1000000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 41, 43, 44, 45, 51, 52, 53, 54, 59, 61, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 74, [10, 37, 57], ⟨58, true, (218599/500000)⟩⟩, ⟨.polynomial 75, [10, 35, 60], ⟨249, true, (17449/40000)⟩⟩, ⟨.polynomial 60, [37, 71, 21], ⟨125, true, (435937/1000000)⟩⟩, ⟨.polynomial 61, [73, 20, 60], ⟨258, true, (46263/125000)⟩⟩, ⟨.polynomial 76, [73, 16, 27], ⟨127, true, (348363/1000000)⟩⟩, ⟨.polynomial 62, [74, 73, 20], ⟨129, true, (179031/500000)⟩⟩, ⟨.polynomial 63, [70, 69, 19], ⟨359, true, (6031/20000)⟩⟩, ⟨.polynomial 77, [69, 31, 28], ⟨456, true, (78081/250000)⟩⟩]
def state90 : List Endpoint := [⟨456, true, (78081/250000)⟩, ⟨359, true, (6031/20000)⟩, ⟨129, true, (179031/500000)⟩, ⟨127, true, (348363/1000000)⟩, ⟨258, true, (46263/125000)⟩, ⟨125, true, (435937/1000000)⟩, ⟨249, true, (17449/40000)⟩, ⟨58, true, (218599/500000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 64, [68, 19, 64], ⟨148, true, (37697/125000)⟩⟩, ⟨.polynomial 65, [33, 68, 25], ⟨469, true, (171993/500000)⟩⟩, ⟨.polynomial 66, [31, 67, 28], ⟨568, true, (17173/50000)⟩⟩, ⟨.polynomial 1, [19, 86, 90, 49, 61], ⟨15, true, (121941/1000000)⟩⟩, ⟨.polynomial 2, [20, 86, 90, 11, 63], ⟨56, true, (94137/500000)⟩⟩, ⟨.polynomial 3, [86, 52, 84, 20, 56], ⟨234, true, (123981/1000000)⟩⟩, ⟨.polynomial 4, [21, 82, 12, 83, 56], ⟨246, true, (188053/1000000)⟩⟩, ⟨.polynomial 5, [23, 81, 16, 44, 68], ⟨358, true, (571/4000)⟩⟩]
def state91 : List Endpoint := [⟨358, true, (571/4000)⟩, ⟨246, true, (188053/1000000)⟩, ⟨234, true, (123981/1000000)⟩, ⟨56, true, (94137/500000)⟩, ⟨15, true, (121941/1000000)⟩, ⟨568, true, (17173/50000)⟩, ⟨469, true, (171993/500000)⟩, ⟨148, true, (37697/125000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 88, [94, 0, 17, 38, 68], ⟨368, true, (173611/1000000)⟩⟩, ⟨.polynomial 8, [3, 8, 24, 83, 44], ⟨248, true, (30341/250000)⟩⟩, ⟨.polynomial 68, [25, 42, 3, 78, 32], ⟨247, true, (34143/200000)⟩⟩, ⟨.polynomial 10, [27, 77, 7, 12, 45], ⟨59, true, (120839/1000000)⟩⟩, ⟨.polynomial 69, [28, 41, 7, 84, 40], ⟨57, true, (172083/1000000)⟩⟩, ⟨.polynomial 13, [28, 79, 15, 49, 65], ⟨149, true, (70893/500000)⟩⟩, ⟨.polynomial 89, [91, 0, 16, 47, 68], ⟨169, true, (172079/1000000)⟩⟩, ⟨.polynomial 70, [58, 24, 12, 105, 19, 101, 75], ⟨268, true, (32489/250000)⟩⟩]
def state92 : List Endpoint := [⟨268, true, (32489/250000)⟩, ⟨169, true, (172079/1000000)⟩, ⟨149, true, (70893/500000)⟩, ⟨57, true, (172083/1000000)⟩, ⟨59, true, (120839/1000000)⟩, ⟨247, true, (34143/200000)⟩, ⟨248, true, (30341/250000)⟩, ⟨368, true, (173611/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 18, [55, 101, 88, 30, 94, 27, 73], ⟨237, true, (161627/1000000)⟩⟩, ⟨.polynomial 20, [32, 99, 16, 105, 7, 101, 68], ⟨46, true, (65357/500000)⟩⟩, ⟨.polynomial 21, [17, 30, 56, 103, 8, 62, 72], ⟨78, true, (86077/500000)⟩⟩, ⟨.polynomial 23, [59, 97, 87, 32, 104, 24, 74], ⟨17, true, (81811/500000)⟩⟩, ⟨.polynomial 26, [2, 22, 18, 109, 28, 97, 74], ⟨69, true, (65297/500000)⟩⟩, ⟨.polynomial 27, [37, 97, 22, 109, 9, 101, 79], ⟨256, true, (32171/250000)⟩⟩, ⟨.polynomial 28, [23, 34, 10, 5, 63, 100, 82], ⟨279, true, (172543/1000000)⟩⟩, ⟨.polynomial 29, [39, 42, 15, 108, 32, 93, 79], ⟨347, true, (76769/500000)⟩⟩]
def state93 : List Endpoint := [⟨347, true, (76769/500000)⟩, ⟨279, true, (172543/1000000)⟩, ⟨256, true, (32171/250000)⟩, ⟨69, true, (65297/500000)⟩, ⟨17, true, (81811/500000)⟩, ⟨78, true, (86077/500000)⟩, ⟨46, true, (65357/500000)⟩, ⟨237, true, (161627/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨347, true, (76769/500000)⟩, ⟨279, true, (172543/1000000)⟩, ⟨256, true, (32171/250000)⟩, ⟨69, true, (65297/500000)⟩, ⟨17, true, (81811/500000)⟩, ⟨78, true, (86077/500000)⟩, ⟨46, true, (65357/500000)⟩, ⟨237, true, (161627/1000000)⟩, ⟨268, true, (32489/250000)⟩, ⟨169, true, (172079/1000000)⟩, ⟨149, true, (70893/500000)⟩, ⟨57, true, (172083/1000000)⟩, ⟨247, true, (34143/200000)⟩, ⟨368, true, (173611/1000000)⟩, ⟨358, true, (571/4000)⟩, ⟨246, true, (188053/1000000)⟩, ⟨234, true, (123981/1000000)⟩, ⟨56, true, (94137/500000)⟩, ⟨15, true, (121941/1000000)⟩, ⟨148, true, (37697/125000)⟩, ⟨456, true, (78081/250000)⟩, ⟨359, true, (6031/20000)⟩, ⟨129, true, (179031/500000)⟩, ⟨127, true, (348363/1000000)⟩, ⟨38, true, (179797/500000)⟩, ⟨37, true, (348477/1000000)⟩, ⟨124, true, (360181/500000)⟩, ⟨35, true, (180249/250000)⟩, ⟨478, true, (14447/125000)⟩, ⟨579, true, (2311/20000)⟩, ⟨146, false, (564661/1000000)⟩, ⟨356, false, (8777/15625)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 33, 34, 39, 40, 43, 45, 46, 52, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 108, 109, 110, 112, 114] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 30, [26, 29, 10, 60, 22, 52, 36], ⟨157, true, (7613/50000)⟩⟩, ⟨.polynomial 31, [28, 47, 15, 5, 25, 0, 40], ⟨137, true, (85691/500000)⟩⟩, ⟨.polynomial 38, [67, 64, 15], ⟨38, true, (359611/1000000)⟩⟩, ⟨.polynomial 40, [67, 7, 53], ⟨14, true, (174811/500000)⟩⟩, ⟨.polynomial 41, [15, 9, 51], ⟨58, true, (437237/1000000)⟩⟩, ⟨.polynomial 42, [12, 65, 59], ⟨235, true, (347627/1000000)⟩⟩, ⟨.polynomial 43, [18, 7, 55], ⟨249, true, (218129/500000)⟩⟩, ⟨.polynomial 45, [66, 65, 16], ⟨129, true, (358079/1000000)⟩⟩]
def state94 : List Endpoint := [⟨129, true, (358079/1000000)⟩, ⟨249, true, (218129/500000)⟩, ⟨235, true, (347627/1000000)⟩, ⟨58, true, (437237/1000000)⟩, ⟨14, true, (174811/500000)⟩, ⟨38, true, (359611/1000000)⟩, ⟨137, true, (85691/500000)⟩, ⟨157, true, (7613/50000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 46, [8, 61, 57], ⟨349, true, (169769/500000)⟩⟩, ⟨.polynomial 47, [8, 56, 55], ⟨158, true, (16913/50000)⟩⟩, ⟨.polynomial 84, [30, 41], ⟨345, true, (140827/1000000)⟩⟩, ⟨.polynomial 85, [31, 41], ⟨145, true, (139931/1000000)⟩⟩, ⟨.polynomial 87, [1], ⟨135, false, (859173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 21, 75, 79, 9, 39, 32], ⟨146, true, (76347/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 22, 76, 80, 78, 26, 42], ⟨467, true, (13693/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [60, 23, 77, 81, 19, 38, 61], ⟨167, true, (37851/250000)⟩⟩]
def state95 : List Endpoint := [⟨167, true, (37851/250000)⟩, ⟨467, true, (13693/125000)⟩, ⟨146, true, (76347/200000)⟩, ⟨135, false, (859173/1000000)⟩, ⟨145, true, (139931/1000000)⟩, ⟨345, true, (140827/1000000)⟩, ⟨158, true, (16913/50000)⟩, ⟨349, true, (169769/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 74, 19, 82, 43, 10, 37], ⟨356, true, (381537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 75, 20, 83, 42, 24, 70], ⟨367, true, (151129/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [62, 76, 21, 84, 29, 78, 47], ⟨567, true, (109791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [61, 2, 36, 84, 16, 33], ⟨368, true, (86811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [61, 0, 82, 85, 47, 15], ⟨56, true, (4707/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [62, 1, 83, 86, 39, 76, 11], ⟨156, true, (53567/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [59, 8, 81, 37, 14, 32], ⟨169, true, (172091/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [57, 0, 81, 82, 49, 16], ⟨246, true, (94029/500000)⟩⟩]
def state96 : List Endpoint := [⟨246, true, (94029/500000)⟩, ⟨169, true, (172091/1000000)⟩, ⟨156, true, (53567/250000)⟩, ⟨56, true, (4707/25000)⟩, ⟨368, true, (86811/500000)⟩, ⟨567, true, (109791/1000000)⟩, ⟨367, true, (151129/1000000)⟩, ⟨356, true, (381537/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨246, true, (94029/500000)⟩, ⟨169, true, (172091/1000000)⟩, ⟨156, true, (53567/250000)⟩, ⟨56, true, (4707/25000)⟩, ⟨368, true, (86811/500000)⟩, ⟨567, true, (109791/1000000)⟩, ⟨367, true, (151129/1000000)⟩, ⟨356, true, (381537/1000000)⟩, ⟨167, true, (37851/250000)⟩, ⟨467, true, (13693/125000)⟩, ⟨146, true, (76347/200000)⟩, ⟨135, false, (859173/1000000)⟩, ⟨145, true, (139931/1000000)⟩, ⟨345, true, (140827/1000000)⟩, ⟨349, true, (169769/500000)⟩, ⟨235, true, (347627/1000000)⟩, ⟨14, true, (174811/500000)⟩, ⟨137, true, (85691/500000)⟩, ⟨157, true, (7613/50000)⟩, ⟨347, true, (76769/500000)⟩, ⟨256, true, (32171/250000)⟩, ⟨46, true, (65357/500000)⟩, ⟨234, true, (123981/1000000)⟩, ⟨148, true, (37697/125000)⟩, ⟨359, true, (6031/20000)⟩, ⟨158, false, (77979120507/100000000000)⟩, ⟨349, false, (40274172883/50000000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 22, 23, 24, 26, 30, 40, 43, 45, 56, 57, 58, 59, 61, 62, 64, 66, 67, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [27, 1, 44, 45, 22, 43, 14], ⟨346, true, (27013/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [27, 38, 41, 20, 48, 1, 45], ⟨267, true, (4159/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 20, 19, 43, 44, 41, 25], ⟨478, true, (115577/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [28, 37, 38, 21, 6, 52, 51], ⟨67, true, (104363/1000000)⟩⟩, ⟨.polynomial 50, [0, 9], ⟨35, true, (180251/250000)⟩⟩, ⟨.polynomial 51, [3, 14], ⟨124, true, (720369/1000000)⟩⟩, ⟨.polynomial 52, [58, 27, 6], ⟨24, true, (102943/250000)⟩⟩, ⟨.polynomial 53, [59, 10, 27], ⟨25, true, (102491/250000)⟩⟩]
def state97 : List Endpoint := [⟨25, true, (102491/250000)⟩, ⟨24, true, (102943/250000)⟩, ⟨124, true, (720369/1000000)⟩, ⟨35, true, (180251/250000)⟩, ⟨67, true, (104363/1000000)⟩, ⟨478, true, (115577/1000000)⟩, ⟨267, true, (4159/40000)⟩, ⟨346, true, (27013/125000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 55, [59, 29, 7], ⟨34, true, (219909/500000)⟩⟩, ⟨.polynomial 73, [60, 5, 15], ⟨37, true, (87123/250000)⟩⟩, ⟨.polynomial 56, [61, 58, 14], ⟨38, true, (179811/500000)⟩⟩, ⟨.polynomial 60, [31, 56, 13], ⟨125, true, (27247/62500)⟩⟩, ⟨.polynomial 76, [57, 10, 20], ⟨127, true, (348379/1000000)⟩⟩, ⟨.polynomial 62, [58, 57, 14], ⟨129, true, (358091/1000000)⟩⟩, ⟨.polynomial 64, [52, 11, 48], ⟨148, true, (301577/1000000)⟩⟩, ⟨.polynomial 5, [10, 57, 4, 28, 48], ⟨358, true, (142763/1000000)⟩⟩]
def state98 : List Endpoint := [⟨358, true, (142763/1000000)⟩, ⟨148, true, (301577/1000000)⟩, ⟨129, true, (358091/1000000)⟩, ⟨127, true, (348379/1000000)⟩, ⟨125, true, (27247/62500)⟩, ⟨38, true, (179811/500000)⟩, ⟨37, true, (87123/250000)⟩, ⟨34, true, (219909/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨358, true, (142763/1000000)⟩, ⟨148, true, (301577/1000000)⟩, ⟨129, true, (358091/1000000)⟩, ⟨127, true, (348379/1000000)⟩, ⟨125, true, (27247/62500)⟩, ⟨38, true, (179811/500000)⟩, ⟨37, true, (87123/250000)⟩, ⟨34, true, (219909/500000)⟩, ⟨25, true, (102491/250000)⟩, ⟨24, true, (102943/250000)⟩, ⟨124, true, (720369/1000000)⟩, ⟨35, true, (180251/250000)⟩, ⟨478, true, (115577/1000000)⟩, ⟨356, true, (381537/1000000)⟩, ⟨146, true, (76347/200000)⟩, ⟨145, true, (139931/1000000)⟩, ⟨235, true, (347627/1000000)⟩, ⟨14, true, (174811/500000)⟩, ⟨359, true, (6031/20000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (86671/100000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 23, 26, 28, 31, 32, 40, 44, 45, 46, 47, 48, 52, 54, 57, 58, 60, 61, 62, 64, 66, 67, 69] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 88, [33, 0, 5, 13, 23], ⟨368, true, (173629/1000000)⟩⟩, ⟨.polynomial 13, [11, 25, 3, 16, 20], ⟨149, true, (141799/1000000)⟩⟩, ⟨.polynomial 89, [31, 0, 4, 16, 22], ⟨169, true, (172097/1000000)⟩⟩, ⟨.polynomial 18, [19, 35, 29, 12, 33, 10, 25], ⟨237, true, (161633/1000000)⟩⟩, ⟨.polynomial 23, [21, 34, 29, 12, 36, 8, 25], ⟨17, true, (163629/1000000)⟩⟩, ⟨.polynomial 38, [38, 36, 4], ⟨38, true, (359629/1000000)⟩⟩, ⟨.polynomial 40, [38, 1, 31], ⟨14, true, (349629/1000000)⟩⟩, ⟨.polynomial 42, [3, 37, 33], ⟨235, true, (347633/1000000)⟩⟩]
def state99 : List Endpoint := [⟨235, true, (347633/1000000)⟩, ⟨14, true, (349629/1000000)⟩, ⟨38, true, (359629/1000000)⟩, ⟨17, true, (163629/1000000)⟩, ⟨237, true, (161633/1000000)⟩, ⟨169, true, (172097/1000000)⟩, ⟨149, true, (141799/1000000)⟩, ⟨368, true, (173629/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 45, [37, 36, 5], ⟨129, true, (358097/1000000)⟩⟩]
def state100 : List Endpoint := [⟨129, true, (358097/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-359629/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-349629/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-347633/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-720369/1000000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-358097/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-6031/20000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-301577/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-115577/1000000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-87123/250000),[])]
def factor18 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-348379/1000000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6]), (1,[1])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
def factor28 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor30 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-180251/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state100, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (359629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((359629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (349629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((349629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (347633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((347633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (720369/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((720369/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (358097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((358097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (6031/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((6031/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (301577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((301577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨478, true, (115577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((115577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (87123/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((87123/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (348379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((348379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨35, true, (180251/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((180251/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((47/320),(494901/1000000)), ((214709/1000000),(501009/1000000)), ((592639/1000000),(841877/1000000)), ((246893/500000),(839869/1000000)), ((498873/1000000),(841877/1000000)), ((119141/200000),(839869/1000000)), ((214709/1000000),(427497/1000000)), ((90257/500000),(422871/1000000)), ((436499/1000000),(150829/200000)), ((214427/500000),(750861/1000000)), ((825067/1000000),1), ((126783/500000),(542953/1000000)), ((52221/200000),(136773/250000)), ((414841/500000),1)]

def box0 : Box := [((34741/250000),(261163/500000)), ((6171/31250),(519077/1000000)), ((273177/500000),(860089/1000000)), ((92707/200000),(86671/100000)), ((231449/500000),(86671/100000)), ((281209/500000),(174391/200000)), ((6171/31250),(233819/500000)), ((6841/40000),(468697/1000000)), ((25033/62500),(220/251)), ((374081/1000000),(777141/1000000)), ((759387/1000000),1), ((202003/1000000),(31657/55000)), ((14553/62500),(31657/55000)), ((2917/4000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(34741/250000)⟩, ⟨1,11,true,(202003/1000000)⟩, ⟨2,0,false,(261163/500000)⟩, ⟨3,1,false,(519077/1000000)⟩, ⟨4,5,true,(281209/500000)⟩, ⟨5,12,true,(14553/62500)⟩, ⟨6,2,false,(860089/1000000)⟩, ⟨6,10,true,(759387/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpppmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((34741/250000),(261163/500000)), ((6171/31250),(519077/1000000)), ((273177/500000),(860089/1000000)), ((92707/200000),(86671/100000)), ((231449/500000),(86671/100000)), ((281209/500000),(853281/1000000)), ((6171/31250),(233819/500000)), ((10721/62500),(89987/200000)), ((25033/62500),(846599/1000000)), ((374081/1000000),(15433/20000)), ((759387/1000000),1), ((202003/1000000),(141599/250000)), ((14553/62500),(14129/25000)), ((787279/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(14129/25000)⟩, ⟨8,11,false,(141599/250000)⟩, ⟨9,5,false,(853281/1000000)⟩, ⟨9,13,true,(787279/1000000)⟩, ⟨10,8,false,(846599/1000000)⟩, ⟨11,9,false,(15433/20000)⟩, ⟨12,7,true,(10721/62500)⟩, ⟨13,7,false,(89987/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((2193/15625),(261163/500000)), ((6171/31250),(519077/1000000)), ((273177/500000),(860089/1000000)), ((92707/200000),(853281/1000000)), ((231449/500000),(860089/1000000)), ((281209/500000),(853281/1000000)), ((6323/31250),(111703/250000)), ((10721/62500),(89987/200000)), ((213161/500000),(772199/1000000)), ((419381/1000000),(15433/20000)), ((759387/1000000),1), ((202003/1000000),(141599/250000)), ((14553/62500),(14129/25000)), ((787279/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(6323/31250)⟩, ⟨15,6,false,(111703/250000)⟩, ⟨16,8,false,(772199/1000000)⟩, ⟨17,9,true,(419381/1000000)⟩, ⟨18,8,true,(213161/500000)⟩, ⟨19,3,false,(853281/1000000)⟩, ⟨20,4,false,(860089/1000000)⟩, ⟨21,0,true,(2193/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((2193/15625),(261163/500000)), ((6323/31250),(519077/1000000)), ((280477/500000),(214301/250000)), ((466361/1000000),(851047/1000000)), ((92707/200000),(214301/250000)), ((281209/500000),(851047/1000000)), ((6323/31250),(111703/250000)), ((10721/62500),(89987/200000)), ((213161/500000),(772199/1000000)), ((419381/1000000),(15433/20000)), ((759387/1000000),1), ((202003/1000000),(141599/250000)), ((14553/62500),(14129/25000)), ((787279/1000000),1)]
def cutGroup3 : List Cut := [⟨22,2,false,(214301/250000)⟩, ⟨23,4,false,(214301/250000)⟩, ⟨24,3,false,(851047/1000000)⟩, ⟨25,5,false,(851047/1000000)⟩, ⟨26,1,true,(6323/31250)⟩, ⟨27,4,true,(92707/200000)⟩, ⟨28,3,true,(466361/1000000)⟩, ⟨29,2,true,(280477/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((142013/1000000),(250709/500000)), ((6323/31250),(509571/1000000)), ((71509/125000),(849699/1000000)), ((466361/1000000),(851047/1000000)), ((92707/200000),(214301/250000)), ((58459/100000),(851047/1000000)), ((6323/31250),(111703/250000)), ((10721/62500),(89987/200000)), ((213161/500000),(772199/1000000)), ((419381/1000000),(15433/20000)), ((759387/1000000),1), ((232289/1000000),(141599/250000)), ((250459/1000000),(14129/25000)), ((787279/1000000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(142013/1000000)⟩, ⟨1,11,true,(232289/1000000)⟩, ⟨30,2,true,(71509/125000)⟩, ⟨2,0,false,(250709/500000)⟩, ⟨3,1,false,(509571/1000000)⟩, ⟨4,5,true,(58459/100000)⟩, ⟨5,12,true,(250459/1000000)⟩, ⟨6,2,false,(849699/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((142013/1000000),(250709/500000)), ((6323/31250),(509571/1000000)), ((71509/125000),(849699/1000000)), ((466361/1000000),(851047/1000000)), ((237167/500000),(214301/250000)), ((58459/100000),(211681/250000)), ((6323/31250),(111703/250000)), ((10721/62500),(89987/200000)), ((213161/500000),(772199/1000000)), ((419381/1000000),(757063/1000000)), ((798149/1000000),1), ((232289/1000000),(54947/100000)), ((250459/1000000),(277827/500000)), ((814457/1000000),1)]
def cutGroup5 : List Cut := [⟨6,10,true,(798149/1000000)⟩, ⟨7,4,true,(471573/1000000)⟩, ⟨7,12,false,(277827/500000)⟩, ⟨8,11,false,(54947/100000)⟩, ⟨9,4,true,(237167/500000)⟩, ⟨9,5,false,(211681/250000)⟩, ⟨9,13,true,(814457/1000000)⟩, ⟨11,9,false,(757063/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((142013/1000000),(250709/500000)), ((6323/31250),(509571/1000000)), ((71509/125000),(849699/1000000)), ((466361/1000000),(211681/250000)), ((237167/500000),(214301/250000)), ((58459/100000),(211681/250000)), ((209443/1000000),(218191/500000)), ((88393/500000),(429889/1000000)), ((432869/1000000),(762381/1000000)), ((424729/1000000),(757063/1000000)), ((798149/1000000),1), ((232289/1000000),(54947/100000)), ((250459/1000000),(277827/500000)), ((814457/1000000),1)]
def cutGroup6 : List Cut := [⟨12,7,true,(88393/500000)⟩, ⟨13,7,false,(429889/1000000)⟩, ⟨14,6,true,(209443/1000000)⟩, ⟨15,6,false,(218191/500000)⟩, ⟨16,8,false,(762381/1000000)⟩, ⟨17,9,true,(424729/1000000)⟩, ⟨18,8,true,(432869/1000000)⟩, ⟨19,3,false,(211681/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((143659/1000000),(250709/500000)), ((209443/1000000),(509571/1000000)), ((71509/125000),(424321/500000)), ((235277/500000),(84453/100000)), ((237167/500000),(424321/500000)), ((58459/100000),(84453/100000)), ((209443/1000000),(218191/500000)), ((88393/500000),(429889/1000000)), ((432869/1000000),(762381/1000000)), ((424729/1000000),(757063/1000000)), ((798149/1000000),1), ((232289/1000000),(54947/100000)), ((250459/1000000),(277827/500000)), ((814457/1000000),1)]
def cutGroup7 : List Cut := [⟨20,4,false,(849699/1000000)⟩, ⟨21,0,true,(143659/1000000)⟩, ⟨22,2,false,(424321/500000)⟩, ⟨23,4,false,(424321/500000)⟩, ⟨24,3,false,(84453/100000)⟩, ⟨25,5,false,(84453/100000)⟩, ⟨26,1,true,(209443/1000000)⟩, ⟨28,3,true,(235277/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((72747/500000),(494901/1000000)), ((209443/1000000),(501009/1000000)), ((592639/1000000),(842631/1000000)), ((235277/500000),(84453/100000)), ((237167/500000),(424321/500000)), ((119141/200000),(84453/100000)), ((209443/1000000),(218191/500000)), ((88393/500000),(429889/1000000)), ((432869/1000000),(762381/1000000)), ((424729/1000000),(757063/1000000)), ((798149/1000000),1), ((126783/500000),(54947/100000)), ((52221/200000),(277827/500000)), ((814457/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(72747/500000)⟩, ⟨1,11,true,(126783/500000)⟩, ⟨30,2,true,(592639/1000000)⟩, ⟨2,0,false,(494901/1000000)⟩, ⟨3,1,false,(501009/1000000)⟩, ⟨4,5,true,(119141/200000)⟩, ⟨5,12,true,(52221/200000)⟩, ⟨6,2,false,(842631/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((72747/500000),(494901/1000000)), ((209443/1000000),(501009/1000000)), ((592639/1000000),(842631/1000000)), ((246893/500000),(84453/100000)), ((498873/1000000),(424321/500000)), ((119141/200000),(841713/1000000)), ((209443/1000000),(218191/500000)), ((88393/500000),(429889/1000000)), ((432869/1000000),(762381/1000000)), ((424729/1000000),(757063/1000000)), ((825067/1000000),1), ((126783/500000),(542953/1000000)), ((52221/200000),(136773/250000)), ((414841/500000),1)]
def cutGroup9 : List Cut := [⟨6,3,true,(60233/125000)⟩, ⟨6,10,true,(825067/1000000)⟩, ⟨7,4,true,(498873/1000000)⟩, ⟨7,12,false,(136773/250000)⟩, ⟨8,3,true,(246893/500000)⟩, ⟨8,11,false,(542953/1000000)⟩, ⟨9,5,false,(841713/1000000)⟩, ⟨9,13,true,(414841/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((72747/500000),(494901/1000000)), ((209443/1000000),(501009/1000000)), ((592639/1000000),(842631/1000000)), ((246893/500000),(84453/100000)), ((498873/1000000),(424321/500000)), ((119141/200000),(841713/1000000)), ((214709/1000000),(427497/1000000)), ((90257/500000),(422871/1000000)), ((436499/1000000),(150829/200000)), ((214427/500000),(750861/1000000)), ((825067/1000000),1), ((126783/500000),(542953/1000000)), ((52221/200000),(136773/250000)), ((414841/500000),1)]
def cutGroup10 : List Cut := [⟨11,9,false,(750861/1000000)⟩, ⟨12,7,true,(90257/500000)⟩, ⟨13,7,false,(422871/1000000)⟩, ⟨14,6,true,(214709/1000000)⟩, ⟨15,6,false,(427497/1000000)⟩, ⟨16,8,false,(150829/200000)⟩, ⟨17,9,true,(214427/500000)⟩, ⟨18,8,true,(436499/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,3,false,(841713/1000000)⟩, ⟨20,4,false,(842631/1000000)⟩, ⟨21,0,true,(47/320)⟩, ⟨22,2,false,(841877/1000000)⟩, ⟨23,4,false,(841877/1000000)⟩, ⟨24,3,false,(839869/1000000)⟩, ⟨25,5,false,(839869/1000000)⟩, ⟨26,1,true,(214709/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state100, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  exact coordinate_bounds p hbox hs hstate100


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (7,0,8) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8021017069/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4390395469/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((32391336019/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-10042485281/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((669464869/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((3891740597/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-62745538907/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((318076927/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-129263933257/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-180861970767/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-878077881/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((732753241/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-13356485171/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,8) true) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨468, false, (460418469173/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨135, false, (841877/1000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨134, false, (839869/1000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨16, false, (148126428009/500000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨14, false, (346497/500000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨13, false, (291707854869/500000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨25, false, (167426228517/250000000000)⟩, ⟨24, false, (83466634089/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (95364789263/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (160131/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨345, true, (158123/1000000)⟩, ⟨289, true, (243844186457/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (40010227373/125000000000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (19199345781/50000000000)⟩, ⟨249, true, (74476725927/200000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (249927890543/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (370436325969/1000000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (40953175333/125000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (352467988129/1000000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (147869127447/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((147869127447/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (692333954903/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((692333954903/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (460418469173/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((460418469173/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (293684189951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((293684189951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (841877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((841877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (342903064523/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((342903064523/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (839869/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((839869/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (539712683127/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((539712683127/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (194029615639/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((194029615639/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (196823366573/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((196823366573/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (95297663093/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((95297663093/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (839869/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((839869/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (80621849387/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((80621849387/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (19599/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((19599/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (148126428009/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((148126428009/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (799899740757/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((799899740757/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (346497/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((346497/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (680060468697/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((680060468697/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51109149/64000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51109149/64000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (133838718401/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((133838718401/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (291707854869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((291707854869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (841877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((841877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (98165203117/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((98165203117/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (523815522783/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((523815522783/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (129743871117/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((129743871117/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (167426228517/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((167426228517/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (83466634089/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((83466634089/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (95364789263/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-95364789263/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (160131/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-160131/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (256943921673/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-256943921673/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (509901738037/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-509901738037/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (158123/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-158123/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (243844186457/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-243844186457/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (40010227373/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-40010227373/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (19199345781/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-19199345781/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (74476725927/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-74476725927/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (249927890543/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-249927890543/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (370436325969/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-370436325969/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (40953175333/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-40953175333/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (352467988129/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-352467988129/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(1,[35, 569]), (-1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (6,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (1,4,8,6,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(1,[356, 578]), (-1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(1,[236, 156]), (-1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C109

namespace C110
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(-1,[356, 78]), (-1,[567, 38]), (1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 9 0 4 1 7
def clause : Clause := [[(-1,[14, 279]), (-1,[147, 29]), (1,[17, 249]), (-1,[47, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 4 8 6 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,6) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C109.terms (by
      have h := p.upper_area.1
      norm_num [C109.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C110.terms (by
      have h := p.upper_area.2
      norm_num [C110.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 79, 67], ⟨368, false, (69871/200000)⟩⟩, ⟨.polynomial 1, [13, 58, 41], ⟨247, false, (18359/40000)⟩⟩, ⟨.polynomial 2, [57, 54, 30], ⟨129, true, (70341/250000)⟩⟩, ⟨.polynomial 2, [10, 58, 55], ⟨169, false, (353713/1000000)⟩⟩, ⟨.polynomial 3, [85, 73, 84, 75, 22], ⟨15, true, (3541/31250)⟩⟩, ⟨.polynomial 4, [86, 72, 84, 77, 24], ⟨56, true, (18491/100000)⟩⟩, ⟨.polynomial 5, [70, 66, 68, 67, 14], ⟨234, true, (116591/1000000)⟩⟩, ⟨.polynomial 6, [0, 4, 71, 66, 18], ⟨239, true, (81381/500000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (81381/500000)⟩, ⟨234, true, (116591/1000000)⟩, ⟨56, true, (18491/100000)⟩, ⟨15, true, (3541/31250)⟩, ⟨169, false, (353713/1000000)⟩, ⟨129, true, (70341/250000)⟩, ⟨247, false, (18359/40000)⟩, ⟨368, false, (69871/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [69, 60, 67, 63, 15], ⟨246, true, (22969/125000)⟩⟩, ⟨.polynomial 8, [64, 60, 62, 61, 16], ⟨268, true, (24293/250000)⟩⟩, ⟨.polynomial 9, [91, 58, 87, 60, 32], ⟨358, true, (138361/1000000)⟩⟩, ⟨.polynomial 10, [91, 0, 88, 58, 32], ⟨138, true, (54039/250000)⟩⟩, ⟨.polynomial 11, [99, 49, 86, 73, 28], ⟨247, true, (8161/62500)⟩⟩, ⟨.polynomial 12, [95, 49, 88, 61, 19], ⟨48, true, (73991/500000)⟩⟩, ⟨.polynomial 13, [7, 50, 75, 62, 20], ⟨248, true, (57789/500000)⟩⟩, ⟨.polynomial 14, [101, 60, 96, 72, 28], ⟨57, true, (144281/1000000)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (144281/1000000)⟩, ⟨248, true, (57789/500000)⟩, ⟨48, true, (73991/500000)⟩, ⟨247, true, (8161/62500)⟩, ⟨138, true, (54039/250000)⟩, ⟨358, true, (138361/1000000)⟩, ⟨268, true, (24293/250000)⟩, ⟨246, true, (22969/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [97, 48, 11, 60, 20], ⟨59, true, (14277/125000)⟩⟩, ⟨.polynomial 16, [11, 61, 0, 63, 38], ⟨569, true, (99131/1000000)⟩⟩, ⟨.polynomial 17, [83, 50, 76, 62, 22], ⟨259, true, (79037/500000)⟩⟩, ⟨.polynomial 18, [99, 55, 94, 7, 25], ⟨18, true, (20561/125000)⟩⟩, ⟨.polynomial 19, [81, 52, 17, 61, 29], ⟨149, true, (139207/1000000)⟩⟩, ⟨.polynomial 20, [104, 58, 95, 75, 19], ⟨17, true, (14133/125000)⟩⟩, ⟨.polynomial 21, [83, 99, 58, 110, 7, 102, 44], ⟨128, true, (320657/1000000)⟩⟩, ⟨.polynomial 22, [5, 111, 75, 104, 4, 102, 41], ⟨256, true, (55387/500000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (55387/500000)⟩, ⟨128, true, (320657/1000000)⟩, ⟨17, true, (14133/125000)⟩, ⟨149, true, (139207/1000000)⟩, ⟨18, true, (20561/125000)⟩, ⟨259, true, (79037/500000)⟩, ⟨569, true, (99131/1000000)⟩, ⟨59, true, (14277/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [89, 98, 69, 111, 81, 106, 41], ⟨237, true, (31127/250000)⟩⟩, ⟨.polynomial 24, [86, 92, 61, 109, 10, 95, 33], ⟨46, true, (130441/1000000)⟩⟩, ⟨.polynomial 25, [62, 109, 3, 100, 11, 4, 37], ⟨78, true, (35937/250000)⟩⟩, ⟨.polynomial 26, [82, 93, 79, 7, 24, 94, 51], ⟨169, true, (124683/1000000)⟩⟩, ⟨.polynomial 27, [107, 84, 95, 93, 105, 4, 53], ⟨368, true, (30909/250000)⟩⟩, ⟨.polynomial 28, [104, 86, 66, 115, 103, 87, 41], ⟨17, true, (67913/500000)⟩⟩, ⟨.polynomial 29, [4, 27, 65, 115, 103, 85, 41], ⟨69, true, (105487/1000000)⟩⟩, ⟨.polynomial 30, [112, 83, 75, 115, 14, 94, 49], ⟨256, true, (126613/1000000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (126613/1000000)⟩, ⟨69, true, (105487/1000000)⟩, ⟨17, true, (67913/500000)⟩, ⟨368, true, (30909/250000)⟩, ⟨169, true, (124683/1000000)⟩, ⟨78, true, (35937/250000)⟩, ⟨46, true, (130441/1000000)⟩, ⟨237, true, (31127/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [76, 115, 15, 7, 108, 89, 53], ⟨279, true, (18193/125000)⟩⟩, ⟨.polynomial 32, [112, 0, 101, 25, 111, 85, 56], ⟨367, true, (6517/62500)⟩⟩, ⟨.polynomial 33, [115, 68, 23, 108, 111, 74, 49], ⟨347, true, (129211/1000000)⟩⟩, ⟨.polynomial 34, [96, 64, 14, 92, 32, 75, 45], ⟨157, true, (67981/500000)⟩⟩, ⟨.polynomial 35, [117, 63, 25, 6, 113, 0, 51], ⟨137, true, (37901/250000)⟩⟩, ⟨.polynomial 36, [84, 104, 32, 8, 117, 68, 58], ⟨168, true, (165869/1000000)⟩⟩, ⟨.polynomial 37, [31, 10, 87, 90, 102, 73, 49], ⟨369, true, (166453/1000000)⟩⟩, ⟨.polynomial 38, [123, 13, 30], ⟨24, true, (407193/1000000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (407193/1000000)⟩, ⟨369, true, (166453/1000000)⟩, ⟨168, true, (165869/1000000)⟩, ⟨137, true, (37901/250000)⟩, ⟨157, true, (67981/500000)⟩, ⟨347, true, (129211/1000000)⟩, ⟨367, true, (6517/62500)⟩, ⟨279, true, (18193/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨24, true, (407193/1000000)⟩, ⟨369, true, (166453/1000000)⟩, ⟨168, true, (165869/1000000)⟩, ⟨137, true, (37901/250000)⟩, ⟨157, true, (67981/500000)⟩, ⟨347, true, (129211/1000000)⟩, ⟨367, true, (6517/62500)⟩, ⟨256, true, (126613/1000000)⟩, ⟨69, true, (105487/1000000)⟩, ⟨17, true, (67913/500000)⟩, ⟨368, true, (30909/250000)⟩, ⟨169, true, (124683/1000000)⟩, ⟨78, true, (35937/250000)⟩, ⟨46, true, (130441/1000000)⟩, ⟨237, true, (31127/250000)⟩, ⟨149, true, (139207/1000000)⟩, ⟨59, true, (14277/125000)⟩, ⟨57, true, (144281/1000000)⟩, ⟨248, true, (57789/500000)⟩, ⟨48, true, (73991/500000)⟩, ⟨247, true, (8161/62500)⟩, ⟨358, true, (138361/1000000)⟩, ⟨268, true, (24293/250000)⟩, ⟨246, true, (22969/125000)⟩, ⟨234, true, (116591/1000000)⟩, ⟨56, true, (18491/100000)⟩, ⟨15, true, (3541/31250)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨468, false, (460418469173/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨135, false, (841877/1000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨134, false, (839869/1000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨16, false, (148126428009/500000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨14, false, (346497/500000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨13, false, (291707854869/500000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨25, false, (167426228517/250000000000)⟩, ⟨24, false, (83466634089/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (160131/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨345, true, (158123/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 19, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 95, 97, 101, 102, 103, 104, 107, 108, 109, 110, 114, 119, 120, 121, 124, 125, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [92, 84, 22], ⟨28, true, (70793/250000)⟩⟩, ⟨.polynomial 40, [93, 9, 78], ⟨29, true, (291487/1000000)⟩⟩, ⟨.polynomial 41, [91, 87, 8], ⟨37, true, (9071/31250)⟩⟩, ⟨.polynomial 42, [92, 87, 13], ⟨38, true, (77409/250000)⟩⟩, ⟨.polynomial 43, [93, 12, 5], ⟨39, true, (18247/50000)⟩⟩, ⟨.polynomial 44, [93, 14, 69], ⟨14, true, (160913/500000)⟩⟩, ⟨.polynomial 45, [23, 18, 64], ⟨58, true, (381029/1000000)⟩⟩, ⟨.polynomial 46, [21, 86, 79], ⟨235, true, (77627/250000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (77627/250000)⟩, ⟨58, true, (381029/1000000)⟩, ⟨14, true, (160913/500000)⟩, ⟨39, true, (18247/50000)⟩, ⟨38, true, (77409/250000)⟩, ⟨37, true, (9071/31250)⟩, ⟨29, true, (291487/1000000)⟩, ⟨28, true, (70793/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [28, 87, 75], ⟨245, true, (9893/31250)⟩⟩, ⟨.polynomial 48, [87, 31, 11], ⟨128, true, (356041/1000000)⟩⟩, ⟨.polynomial 49, [88, 87, 21], ⟨129, true, (310683/1000000)⟩⟩, ⟨.polynomial 50, [16, 80, 72], ⟨349, true, (315211/1000000)⟩⟩, ⟨.polynomial 51, [16, 70, 68], ⟨158, true, (160981/500000)⟩⟩, ⟨.polynomial 52, [36, 44], ⟨268, true, (101051/1000000)⟩⟩, ⟨.polynomial 53, [85, 46], ⟨589, true, (14851/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 38, 28, 107, 11, 96, 89], ⟨368, true, (30523/200000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (30523/200000)⟩, ⟨589, true, (14851/125000)⟩, ⟨268, true, (101051/1000000)⟩, ⟨158, true, (160981/500000)⟩, ⟨349, true, (315211/1000000)⟩, ⟨129, true, (310683/1000000)⟩, ⟨128, true, (356041/1000000)⟩, ⟨245, true, (9893/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [70, 23, 41, 108, 102, 5, 76], ⟨169, true, (153103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 3, 101, 109, 11, 97, 80], ⟨146, true, (180853/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 95, 26, 110, 109, 10, 89], ⟨356, true, (14361/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [71, 96, 27, 111, 16, 33, 88], ⟨367, true, (134369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 97, 28, 112, 37, 99, 77], ⟨567, true, (12763/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [71, 2, 46, 110, 71], ⟨56, false, (97463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 94, 39, 19, 41, 96, 88], ⟨478, true, (99073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 93, 110, 112, 42, 97, 86], ⟨468, true, (131413/1000000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (131413/1000000)⟩, ⟨478, true, (99073/1000000)⟩, ⟨56, false, (97463/250000)⟩, ⟨567, true, (12763/125000)⟩, ⟨367, true, (134369/1000000)⟩, ⟨356, true, (14361/40000)⟩, ⟨146, true, (180853/500000)⟩, ⟨169, true, (153103/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [72, 8, 108, 113, 115, 17], ⟨56, true, (747/4000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [73, 9, 109, 114, 76, 99], ⟨346, false, (1551/3125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 10, 110, 115, 76, 47], ⟨356, false, (262673/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 11, 111, 116, 115, 32, 4], ⟨467, true, (20069/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [76, 12, 112, 117, 54, 101, 15], ⟨156, true, (27393/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [77, 13, 113, 118, 45, 100, 14], ⟨569, true, (143639/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [76, 97, 47, 118, 114, 6, 89], ⟨678, true, (25317/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [76, 95, 40, 119, 31, 111], ⟨247, true, (7389/50000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (7389/50000)⟩, ⟨678, true, (25317/200000)⟩, ⟨569, true, (143639/1000000)⟩, ⟨156, true, (27393/125000)⟩, ⟨467, true, (20069/200000)⟩, ⟨356, false, (262673/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨56, true, (747/4000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [77, 96, 41, 120, 31, 50, 22], ⟨278, true, (170339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 91, 45, 50, 127, 25, 114], ⟨237, true, (132087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [76, 106, 113, 0, 32, 29, 50], ⟨79, true, (177681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [76, 102, 114, 3, 112, 97, 5], ⟨679, true, (65711/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [76, 18, 114, 59, 76], ⟨246, false, (385163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [77, 19, 115, 60, 28, 75], ⟨256, false, (325997/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [74, 21, 115, 116, 62, 113, 26], ⟨346, true, (54647/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [75, 22, 116, 117, 79, 54], ⟨146, false, (13161/25000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (13161/25000)⟩, ⟨346, true, (54647/250000)⟩, ⟨256, false, (325997/1000000)⟩, ⟨246, false, (385163/1000000)⟩, ⟨679, true, (65711/500000)⟩, ⟨79, true, (177681/1000000)⟩, ⟨237, true, (132087/1000000)⟩, ⟨278, true, (170339/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, false, (13161/25000)⟩, ⟨346, true, (54647/250000)⟩, ⟨256, false, (325997/1000000)⟩, ⟨246, false, (385163/1000000)⟩, ⟨679, true, (65711/500000)⟩, ⟨79, true, (177681/1000000)⟩, ⟨278, true, (170339/1000000)⟩, ⟨678, true, (25317/200000)⟩, ⟨156, true, (27393/125000)⟩, ⟨467, true, (20069/200000)⟩, ⟨356, false, (262673/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨56, true, (747/4000)⟩, ⟨56, false, (97463/250000)⟩, ⟨567, true, (12763/125000)⟩, ⟨367, true, (134369/1000000)⟩, ⟨356, true, (14361/40000)⟩, ⟨146, true, (180853/500000)⟩, ⟨169, true, (153103/1000000)⟩, ⟨368, true, (30523/200000)⟩, ⟨129, true, (310683/1000000)⟩, ⟨235, true, (77627/250000)⟩, ⟨14, true, (160913/500000)⟩, ⟨38, true, (77409/250000)⟩, ⟨24, true, (407193/1000000)⟩, ⟨137, true, (37901/250000)⟩, ⟨157, true, (67981/500000)⟩, ⟨347, true, (129211/1000000)⟩, ⟨256, true, (126613/1000000)⟩, ⟨46, true, (130441/1000000)⟩, ⟨59, true, (14277/125000)⟩, ⟨248, true, (57789/500000)⟩, ⟨246, true, (22969/125000)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨135, false, (841877/1000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨134, false, (839869/1000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨16, false, (148126428009/500000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (160131/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨345, true, (158123/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 29, 32, 34, 36, 40, 43, 44, 45, 47, 53, 56, 58, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 96, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [41, 18, 75, 76, 43, 59], ⟨156, false, (249973/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [41, 63, 26, 28, 70, 64, 60], ⟨579, true, (28399/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 62, 69, 29, 89, 24, 85], ⟨17, true, (149253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [42, 63, 70, 30, 84, 81, 23], ⟨127, true, (170623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [43, 64, 71, 31, 84, 36, 79], ⟨267, true, (52653/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [43, 31, 30, 75, 77, 69, 66], ⟨478, true, (56773/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [16, 20, 21, 76, 77, 14], ⟨157, true, (138671/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 64, 65, 0, 95, 94, 30], ⟨37, true, (170441/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (170441/500000)⟩, ⟨157, true, (138671/1000000)⟩, ⟨478, true, (56773/500000)⟩, ⟨267, true, (52653/500000)⟩, ⟨127, true, (170623/500000)⟩, ⟨17, true, (149253/1000000)⟩, ⟨579, true, (28399/250000)⟩, ⟨156, false, (249973/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 65, 66, 1, 20, 92, 90], ⟨67, true, (105593/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [45, 66, 67, 2, 30, 90, 88], ⟨237, true, (73601/500000)⟩⟩, ⟨.polynomial 54, [98, 62], ⟨58, true, (203049/500000)⟩⟩, ⟨.polynomial 55, [11, 59], ⟨14, false, (683303/1000000)⟩⟩, ⟨.polynomial 56, [90, 53], ⟨249, true, (201877/500000)⟩⟩, ⟨.polynomial 57, [4, 27], ⟨35, true, (714547/1000000)⟩⟩, ⟨.polynomial 58, [9, 23], ⟨124, true, (712501/1000000)⟩⟩, ⟨.polynomial 59, [104, 27, 43], ⟨25, true, (406363/1000000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (406363/1000000)⟩, ⟨124, true, (712501/1000000)⟩, ⟨35, true, (714547/1000000)⟩, ⟨249, true, (201877/500000)⟩, ⟨14, false, (683303/1000000)⟩, ⟨58, true, (203049/500000)⟩, ⟨237, true, (73601/500000)⟩, ⟨67, true, (105593/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [105, 7, 11], ⟨27, true, (303899/1000000)⟩⟩, ⟨.polynomial 61, [103, 46, 18], ⟨34, true, (442029/1000000)⟩⟩, ⟨.polynomial 0, [104, 100, 37], ⟨38, true, (67723/200000)⟩⟩, ⟨.polynomial 62, [104, 16, 81], ⟨14, true, (335253/1000000)⟩⟩, ⟨.polynomial 63, [105, 25, 80], ⟨49, true, (363681/1000000)⟩⟩, ⟨.polynomial 64, [11, 98, 91], ⟨235, true, (166601/500000)⟩⟩, ⟨.polynomial 65, [50, 98, 30], ⟨125, true, (438757/1000000)⟩⟩, ⟨.polynomial 66, [100, 29, 81], ⟨258, true, (356339/1000000)⟩⟩]
def state12 : List Endpoint := [⟨258, true, (356339/1000000)⟩, ⟨125, true, (438757/1000000)⟩, ⟨235, true, (166601/500000)⟩, ⟨49, true, (363681/1000000)⟩, ⟨14, true, (335253/1000000)⟩, ⟨38, true, (67723/200000)⟩, ⟨34, true, (442029/1000000)⟩, ⟨27, true, (303899/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 2, [100, 99, 42], ⟨129, true, (339103/1000000)⟩⟩, ⟨.polynomial 67, [95, 92, 23], ⟨359, true, (74899/250000)⟩⟩, ⟨.polynomial 68, [88, 20, 83], ⟨148, true, (149773/500000)⟩⟩, ⟨.polynomial 69, [36, 87, 31], ⟨469, true, (324767/1000000)⟩⟩, ⟨.polynomial 70, [42, 86, 35], ⟨568, true, (321689/1000000)⟩⟩, ⟨.polynomial 3, [15, 112, 116, 59, 80], ⟨15, true, (123117/1000000)⟩⟩, ⟨.polynomial 4, [16, 112, 116, 19, 82], ⟨56, true, (97337/500000)⟩⟩, ⟨.polynomial 5, [112, 62, 110, 16, 73], ⟨234, true, (5077/40000)⟩⟩]
def state13 : List Endpoint := [⟨234, true, (5077/40000)⟩, ⟨56, true, (97337/500000)⟩, ⟨15, true, (123117/1000000)⟩, ⟨568, true, (321689/1000000)⟩, ⟨469, true, (324767/1000000)⟩, ⟨148, true, (149773/500000)⟩, ⟨359, true, (74899/250000)⟩, ⟨129, true, (339103/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [17, 107, 19, 108, 73], ⟨246, true, (96173/500000)⟩⟩, ⟨.polynomial 9, [19, 105, 14, 107, 87], ⟨358, true, (76399/500000)⟩⟩, ⟨.polynomial 12, [16, 7, 14, 106, 74], ⟨48, true, (24347/125000)⟩⟩, ⟨.polynomial 13, [3, 8, 20, 107, 75], ⟨248, true, (24833/200000)⟩⟩, ⟨.polynomial 71, [21, 45, 3, 98, 36], ⟨247, true, (169789/1000000)⟩⟩, ⟨.polynomial 15, [23, 96, 7, 11, 75], ⟨59, true, (122747/1000000)⟩⟩, ⟨.polynomial 72, [24, 52, 7, 108, 48], ⟨57, true, (86669/500000)⟩⟩, ⟨.polynomial 17, [17, 98, 16, 13, 77], ⟨259, true, (96473/500000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (96473/500000)⟩, ⟨57, true, (86669/500000)⟩, ⟨59, true, (122747/1000000)⟩, ⟨247, true, (169789/1000000)⟩, ⟨248, true, (24833/200000)⟩, ⟨48, true, (24347/125000)⟩, ⟨358, true, (76399/500000)⟩, ⟨246, true, (96173/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨259, true, (96473/500000)⟩, ⟨57, true, (86669/500000)⟩, ⟨59, true, (122747/1000000)⟩, ⟨247, true, (169789/1000000)⟩, ⟨248, true, (24833/200000)⟩, ⟨48, true, (24347/125000)⟩, ⟨358, true, (76399/500000)⟩, ⟨246, true, (96173/500000)⟩, ⟨234, true, (5077/40000)⟩, ⟨56, true, (97337/500000)⟩, ⟨15, true, (123117/1000000)⟩, ⟨568, true, (321689/1000000)⟩, ⟨469, true, (324767/1000000)⟩, ⟨148, true, (149773/500000)⟩, ⟨359, true, (74899/250000)⟩, ⟨129, true, (339103/1000000)⟩, ⟨258, true, (356339/1000000)⟩, ⟨125, true, (438757/1000000)⟩, ⟨235, true, (166601/500000)⟩, ⟨49, true, (363681/1000000)⟩, ⟨14, true, (335253/1000000)⟩, ⟨38, true, (67723/200000)⟩, ⟨34, true, (442029/1000000)⟩, ⟨27, true, (303899/1000000)⟩, ⟨25, true, (406363/1000000)⟩, ⟨124, true, (712501/1000000)⟩, ⟨35, true, (714547/1000000)⟩, ⟨14, false, (683303/1000000)⟩, ⟨37, true, (170441/500000)⟩, ⟨478, true, (56773/500000)⟩, ⟨127, true, (170623/500000)⟩, ⟨17, true, (149253/1000000)⟩, ⟨579, true, (28399/250000)⟩, ⟨156, false, (249973/500000)⟩, ⟨146, false, (13161/25000)⟩, ⟨256, false, (325997/1000000)⟩, ⟨246, false, (385163/1000000)⟩, ⟨346, false, (1551/3125)⟩, ⟨56, false, (97463/250000)⟩, ⟨356, true, (14361/40000)⟩, ⟨146, true, (180853/500000)⟩, ⟨24, true, (407193/1000000)⟩, ⟨256, true, (126613/1000000)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨135, false, (841877/1000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨134, false, (839869/1000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (160131/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨345, true, (158123/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 32, 34, 36, 37, 38, 39, 40, 42, 43, 51, 53, 56, 57, 64, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [25, 68, 15, 74, 53], ⟨149, true, (9571/62500)⟩⟩, ⟨.polynomial 73, [93, 12, 89, 40, 39], ⟨368, true, (32477/200000)⟩⟩, ⟨.polynomial 74, [85, 14, 84, 42, 38], ⟨169, true, (165753/1000000)⟩⟩, ⟨.polynomial 21, [28, 24, 16, 99, 7, 96, 66], ⟨128, true, (386801/1000000)⟩⟩, ⟨.polynomial 75, [72, 100, 19, 30, 4, 97, 57], ⟨39, true, (387131/1000000)⟩⟩, ⟨.polynomial 76, [47, 26, 16, 101, 21, 97, 67], ⟨268, true, (5033/40000)⟩⟩, ⟨.polynomial 23, [24, 97, 83, 47, 90, 28, 65], ⟨237, true, (161699/1000000)⟩⟩, ⟨.polynomial 24, [32, 95, 20, 101, 11, 97, 59], ⟨46, true, (34037/250000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (34037/250000)⟩, ⟨237, true, (161699/1000000)⟩, ⟨268, true, (5033/40000)⟩, ⟨39, true, (387131/1000000)⟩, ⟨128, true, (386801/1000000)⟩, ⟨169, true, (165753/1000000)⟩, ⟨368, true, (32477/200000)⟩, ⟨149, true, (9571/62500)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [21, 31, 4, 99, 12, 39, 63], ⟨78, true, (43321/250000)⟩⟩, ⟨.polynomial 28, [29, 93, 79, 33, 100, 26, 65], ⟨17, true, (170199/1000000)⟩⟩, ⟨.polynomial 29, [2, 25, 22, 105, 29, 93, 65], ⟨69, true, (131203/1000000)⟩⟩, ⟨.polynomial 30, [37, 93, 25, 105, 13, 97, 71], ⟨256, true, (66199/500000)⟩⟩, ⟨.polynomial 77, [90, 94, 80, 98, 26, 95, 47], ⟨139, true, (1293/5000)⟩⟩, ⟨.polynomial 31, [27, 36, 15, 6, 8, 97, 75], ⟨279, true, (21811/125000)⟩⟩, ⟨.polynomial 33, [40, 43, 20, 105, 35, 87, 72], ⟨347, true, (39641/250000)⟩⟩, ⟨.polynomial 34, [40, 47, 14, 99, 30, 88, 69], ⟨157, true, (16621/100000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (16621/100000)⟩, ⟨347, true, (39641/250000)⟩, ⟨279, true, (21811/125000)⟩, ⟨139, true, (1293/5000)⟩, ⟨256, true, (66199/500000)⟩, ⟨69, true, (131203/1000000)⟩, ⟨17, true, (170199/1000000)⟩, ⟨78, true, (43321/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 78, [95, 106, 21, 92, 37, 56, 79], ⟨168, true, (190039/1000000)⟩⟩, ⟨.polynomial 35, [43, 83, 23, 7, 38, 1, 75], ⟨137, true, (46487/250000)⟩⟩, ⟨.polynomial 37, [26, 15, 98, 100, 105, 30, 73], ⟨369, true, (189397/1000000)⟩⟩, ⟨.polynomial 39, [113, 107, 13], ⟨28, true, (12473/40000)⟩⟩, ⟨.polynomial 40, [114, 9, 102], ⟨29, true, (317203/1000000)⟩⟩, ⟨.polynomial 42, [113, 109, 19], ⟨38, true, (69677/200000)⟩⟩, ⟨.polynomial 43, [114, 11, 3], ⟨39, true, (517/1250)⟩⟩, ⟨.polynomial 44, [114, 13, 93], ⟨14, true, (356199/1000000)⟩⟩]
def state17 : List Endpoint := [⟨14, true, (356199/1000000)⟩, ⟨39, true, (517/1250)⟩, ⟨38, true, (69677/200000)⟩, ⟨29, true, (317203/1000000)⟩, ⟨28, true, (12473/40000)⟩, ⟨369, true, (189397/1000000)⟩, ⟨137, true, (46487/250000)⟩, ⟨168, true, (190039/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [25, 15, 91], ⟨58, true, (219811/500000)⟩⟩, ⟨.polynomial 46, [18, 109, 102], ⟨235, true, (347699/1000000)⟩⟩, ⟨.polynomial 79, [29, 12, 95], ⟨249, true, (437277/1000000)⟩⟩, ⟨.polynomial 48, [110, 21, 10], ⟨128, true, (12777/31250)⟩⟩, ⟨.polynomial 49, [111, 110, 25], ⟨129, true, (351753/1000000)⟩⟩, ⟨.polynomial 50, [14, 104, 98], ⟨349, true, (86141/250000)⟩⟩, ⟨.polynomial 51, [14, 97, 96], ⟨158, true, (35221/100000)⟩⟩, ⟨.polynomial 80, [5, 87], ⟨234, true, (128483/1000000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (128483/1000000)⟩, ⟨158, true, (35221/100000)⟩, ⟨349, true, (86141/250000)⟩, ⟨129, true, (351753/1000000)⟩, ⟨128, true, (12777/31250)⟩, ⟨249, true, (437277/1000000)⟩, ⟨235, true, (347699/1000000)⟩, ⟨58, true, (219811/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [46, 79], ⟨589, true, (127579/1000000)⟩⟩, ⟨.polynomial 81, [46, 67], ⟨468, true, (72699/500000)⟩⟩, ⟨.polynomial 82, [47, 79], ⟨489, true, (63177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [100, 29, 123, 129, 11, 60, 48], ⟨146, true, (193641/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [101, 30, 124, 130, 127, 39, 65], ⟨467, true, (55221/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [102, 31, 125, 131, 27, 67, 103], ⟨167, true, (78101/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [102, 120, 27, 132, 64, 12, 52], ⟨356, true, (96329/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [103, 121, 28, 133, 67, 32, 114], ⟨367, true, (154217/1000000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (154217/1000000)⟩, ⟨356, true, (96329/250000)⟩, ⟨167, true, (78101/500000)⟩, ⟨467, true, (55221/500000)⟩, ⟨146, true, (193641/500000)⟩, ⟨489, true, (63177/500000)⟩, ⟨468, true, (72699/500000)⟩, ⟨589, true, (127579/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨367, true, (154217/1000000)⟩, ⟨356, true, (96329/250000)⟩, ⟨167, true, (78101/500000)⟩, ⟨467, true, (55221/500000)⟩, ⟨146, true, (193641/500000)⟩, ⟨489, true, (63177/500000)⟩, ⟨468, true, (72699/500000)⟩, ⟨589, true, (127579/1000000)⟩, ⟨234, true, (128483/1000000)⟩, ⟨158, true, (35221/100000)⟩, ⟨349, true, (86141/250000)⟩, ⟨129, true, (351753/1000000)⟩, ⟨128, true, (12777/31250)⟩, ⟨249, true, (437277/1000000)⟩, ⟨235, true, (347699/1000000)⟩, ⟨58, true, (219811/500000)⟩, ⟨14, true, (356199/1000000)⟩, ⟨39, true, (517/1250)⟩, ⟨38, true, (69677/200000)⟩, ⟨29, true, (317203/1000000)⟩, ⟨28, true, (12473/40000)⟩, ⟨137, true, (46487/250000)⟩, ⟨157, true, (16621/100000)⟩, ⟨347, true, (39641/250000)⟩, ⟨279, true, (21811/125000)⟩, ⟨139, true, (1293/5000)⟩, ⟨256, true, (66199/500000)⟩, ⟨69, true, (131203/1000000)⟩, ⟨17, true, (170199/1000000)⟩, ⟨78, true, (43321/250000)⟩, ⟨46, true, (34037/250000)⟩, ⟨237, true, (161699/1000000)⟩, ⟨149, true, (9571/62500)⟩, ⟨57, true, (86669/500000)⟩, ⟨59, true, (122747/1000000)⟩, ⟨247, true, (169789/1000000)⟩, ⟨248, true, (24833/200000)⟩, ⟨358, true, (76399/500000)⟩, ⟨246, true, (96173/500000)⟩, ⟨56, true, (97337/500000)⟩, ⟨15, true, (123117/1000000)⟩, ⟨568, true, (321689/1000000)⟩, ⟨469, true, (324767/1000000)⟩, ⟨148, true, (149773/500000)⟩, ⟨359, true, (74899/250000)⟩, ⟨124, true, (712501/1000000)⟩, ⟨35, true, (714547/1000000)⟩, ⟨14, false, (683303/1000000)⟩, ⟨579, true, (28399/250000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨135, false, (841877/1000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨134, false, (839869/1000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨345, true, (158123/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 39, 41, 42, 43, 44, 46, 47, 49, 50, 51, 52, 53, 54, 65, 66, 67, 72, 73, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 89, 27, 101, 33, 91, 48], ⟨567, true, (2773/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [71, 2, 40, 100, 71], ⟨56, false, (363561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [72, 3, 41, 101, 20, 39], ⟨368, true, (17633/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [72, 0, 98, 102, 49, 18], ⟨56, true, (100249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [73, 1, 99, 103, 74, 41], ⟨356, false, (261419/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [74, 2, 100, 104, 45, 90, 14], ⟨156, true, (230797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [75, 3, 101, 105, 40, 50, 13], ⟨569, true, (154307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [74, 88, 40, 105, 102, 13, 48], ⟨678, true, (137629/1000000)⟩⟩]
def state20 : List Endpoint := [⟨678, true, (137629/1000000)⟩, ⟨569, true, (154307/1000000)⟩, ⟨156, true, (230797/1000000)⟩, ⟨356, false, (261419/500000)⟩, ⟨56, true, (100249/500000)⟩, ⟨368, true, (17633/100000)⟩, ⟨56, false, (363561/1000000)⟩, ⟨567, true, (2773/25000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [55, 86, 36, 106, 28, 44, 20], ⟨278, true, (94227/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [74, 93, 100, 40, 28, 26, 43], ⟨79, true, (194711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [75, 94, 101, 41, 21, 35, 86], ⟨179, true, (6237/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [75, 92, 102, 46, 100, 53, 4], ⟨679, true, (142557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [75, 16, 102, 50, 75], ⟨246, false, (359587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [76, 17, 103, 51, 24, 45], ⟨169, true, (89579/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [73, 0, 103, 104, 59, 27], ⟨246, true, (99061/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [74, 1, 104, 105, 23, 102, 25], ⟨346, true, (2893/12500)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (2893/12500)⟩, ⟨246, true, (99061/500000)⟩, ⟨169, true, (89579/500000)⟩, ⟨246, false, (359587/1000000)⟩, ⟨679, true, (142557/1000000)⟩, ⟨179, true, (6237/40000)⟩, ⟨79, true, (194711/1000000)⟩, ⟨278, true, (94227/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [75, 2, 105, 106, 79, 48], ⟨146, false, (13101/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [76, 3, 106, 107, 53, 60, 22], ⟨468, true, (77381/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [76, 96, 39, 41, 62, 97, 94], ⟨579, true, (28969/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [76, 96, 101, 42, 112, 4, 108], ⟨267, true, (21451/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [76, 42, 41, 104, 106, 100, 63], ⟨478, true, (14477/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [16, 20, 21, 105, 67, 17], ⟨57, true, (93627/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [17, 21, 22, 106, 40, 88, 117], ⟨78, false, (397467/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 25, 26, 101, 68, 8], ⟨247, true, (4633/25000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (4633/25000)⟩, ⟨78, false, (397467/1000000)⟩, ⟨57, true, (93627/500000)⟩, ⟨478, true, (14477/125000)⟩, ⟨267, true, (21451/200000)⟩, ⟨579, true, (28969/250000)⟩, ⟨468, true, (77381/500000)⟩, ⟨146, false, (13101/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨247, true, (4633/25000)⟩, ⟨78, false, (397467/1000000)⟩, ⟨57, true, (93627/500000)⟩, ⟨478, true, (14477/125000)⟩, ⟨267, true, (21451/200000)⟩, ⟨579, true, (28969/250000)⟩, ⟨468, true, (77381/500000)⟩, ⟨146, false, (13101/25000)⟩, ⟨346, true, (2893/12500)⟩, ⟨246, true, (99061/500000)⟩, ⟨169, true, (89579/500000)⟩, ⟨246, false, (359587/1000000)⟩, ⟨679, true, (142557/1000000)⟩, ⟨179, true, (6237/40000)⟩, ⟨79, true, (194711/1000000)⟩, ⟨278, true, (94227/500000)⟩, ⟨678, true, (137629/1000000)⟩, ⟨156, true, (230797/1000000)⟩, ⟨356, false, (261419/500000)⟩, ⟨56, true, (100249/500000)⟩, ⟨368, true, (17633/100000)⟩, ⟨56, false, (363561/1000000)⟩, ⟨567, true, (2773/25000)⟩, ⟨367, true, (154217/1000000)⟩, ⟨356, true, (96329/250000)⟩, ⟨167, true, (78101/500000)⟩, ⟨467, true, (55221/500000)⟩, ⟨146, true, (193641/500000)⟩, ⟨129, true, (351753/1000000)⟩, ⟨235, true, (347699/1000000)⟩, ⟨14, true, (356199/1000000)⟩, ⟨157, true, (16621/100000)⟩, ⟨347, true, (39641/250000)⟩, ⟨279, true, (21811/125000)⟩, ⟨256, true, (66199/500000)⟩, ⟨17, true, (170199/1000000)⟩, ⟨78, true, (43321/250000)⟩, ⟨46, true, (34037/250000)⟩, ⟨149, true, (9571/62500)⟩, ⟨59, true, (122747/1000000)⟩, ⟨248, true, (24833/200000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨135, false, (841877/1000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨134, false, (839869/1000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨345, true, (158123/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 35, 38, 40, 46, 47, 48, 50, 52, 53, 54, 56, 58, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 25, 26, 70, 54, 28, 81], ⟨279, false, (15031/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [8, 26, 27, 71, 8], ⟨167, false, (160299/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 68, 69, 33, 21, 90, 88], ⟨67, true, (1343/12500)⟩⟩, ⟨.polynomial 57, [0, 25], ⟨35, true, (72521/100000)⟩⟩, ⟨.polynomial 58, [8, 30], ⟨124, true, (724547/1000000)⟩⟩, ⟨.polynomial 83, [97, 42, 14], ⟨24, true, (42727/100000)⟩⟩, ⟨.polynomial 59, [98, 25, 40], ⟨25, true, (53237/125000)⟩⟩, ⟨.polynomial 60, [99, 4, 11], ⟨27, true, (61539/200000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (61539/200000)⟩, ⟨25, true, (53237/125000)⟩, ⟨24, true, (42727/100000)⟩, ⟨124, true, (724547/1000000)⟩, ⟨35, true, (72521/100000)⟩, ⟨67, true, (1343/12500)⟩, ⟨167, false, (160299/500000)⟩, ⟨279, false, (15031/40000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 61, [98, 45, 16], ⟨34, true, (115147/250000)⟩⟩, ⟨.polynomial 84, [99, 6, 32], ⟨37, true, (354657/1000000)⟩⟩, ⟨.polynomial 0, [100, 96, 30], ⟨38, true, (36233/100000)⟩⟩, ⟨.polynomial 63, [100, 25, 80], ⟨49, true, (380711/1000000)⟩⟩, ⟨.polynomial 85, [14, 48, 79], ⟨58, true, (226769/500000)⟩⟩, ⟨.polynomial 1, [13, 96, 86], ⟨245, true, (9283/25000)⟩⟩, ⟨.polynomial 86, [14, 47, 83], ⟨249, true, (56601/125000)⟩⟩, ⟨.polynomial 65, [49, 97, 32], ⟨125, true, (91239/200000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (91239/200000)⟩, ⟨249, true, (56601/125000)⟩, ⟨245, true, (9283/25000)⟩, ⟨58, true, (226769/500000)⟩, ⟨49, true, (380711/1000000)⟩, ⟨38, true, (36233/100000)⟩, ⟨37, true, (354657/1000000)⟩, ⟨34, true, (115147/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 66, [99, 31, 83], ⟨258, true, (187227/500000)⟩⟩, ⟨.polynomial 87, [99, 21, 42], ⟨127, true, (356457/1000000)⟩⟩, ⟨.polynomial 2, [100, 99, 28], ⟨129, true, (182579/500000)⟩⟩, ⟨.polynomial 67, [95, 93, 24], ⟨359, true, (75469/250000)⟩⟩, ⟨.polynomial 68, [90, 23, 86], ⟨148, true, (37727/125000)⟩⟩, ⟨.polynomial 69, [47, 90, 33], ⟨469, true, (345999/1000000)⟩⟩, ⟨.polynomial 70, [44, 89, 38], ⟨568, true, (341549/1000000)⟩⟩, ⟨.polynomial 3, [19, 110, 114, 62, 83], ⟨15, true, (127339/1000000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (127339/1000000)⟩, ⟨568, true, (341549/1000000)⟩, ⟨469, true, (345999/1000000)⟩, ⟨148, true, (37727/125000)⟩, ⟨359, true, (75469/250000)⟩, ⟨129, true, (182579/500000)⟩, ⟨127, true, (356457/1000000)⟩, ⟨258, true, (187227/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 4, [20, 110, 114, 11, 85], ⟨56, true, (6399/31250)⟩⟩, ⟨.polynomial 5, [110, 65, 109, 20, 77], ⟨234, true, (26291/200000)⟩⟩, ⟨.polynomial 7, [21, 107, 11, 108, 77], ⟨246, true, (101437/500000)⟩⟩, ⟨.polynomial 9, [23, 105, 16, 107, 90], ⟨358, true, (31767/200000)⟩⟩, ⟨.polynomial 88, [22, 7, 58, 68, 83], ⟨48, true, (51551/250000)⟩⟩, ⟨.polynomial 13, [3, 8, 24, 107, 79], ⟨248, true, (127469/1000000)⟩⟩, ⟨.polynomial 89, [16, 68, 25, 101, 84], ⟨145, true, (16297/100000)⟩⟩, ⟨.polynomial 71, [26, 57, 4, 101, 38], ⟨247, true, (94351/500000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (94351/500000)⟩, ⟨145, true, (16297/100000)⟩, ⟨248, true, (127469/1000000)⟩, ⟨48, true, (51551/250000)⟩, ⟨358, true, (31767/200000)⟩, ⟨246, true, (101437/500000)⟩, ⟨234, true, (26291/200000)⟩, ⟨56, true, (6399/31250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 90, [25, 12, 71, 61, 94], ⟨259, true, (20341/100000)⟩⟩, ⟨.polynomial 15, [29, 101, 9, 13, 81], ⟨59, true, (31443/250000)⟩⟩, ⟨.polynomial 72, [30, 56, 9, 110, 52], ⟨57, true, (47569/250000)⟩⟩, ⟨.polynomial 91, [111, 12, 7, 57, 53], ⟨578, true, (94449/1000000)⟩⟩, ⟨.polynomial 19, [31, 104, 17, 5, 89], ⟨149, true, (6447/40000)⟩⟩, ⟨.polynomial 92, [127, 64, 74, 112, 79], ⟨16, true, (98079/1000000)⟩⟩, ⟨.polynomial 73, [128, 15, 124, 62, 59], ⟨368, true, (92967/500000)⟩⟩, ⟨.polynomial 93, [73, 114, 121, 63, 80], ⟨236, true, (19261/200000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (19261/200000)⟩, ⟨368, true, (92967/500000)⟩, ⟨16, true, (98079/1000000)⟩, ⟨149, true, (6447/40000)⟩, ⟨578, true, (94449/1000000)⟩, ⟨57, true, (47569/250000)⟩, ⟨59, true, (31443/250000)⟩, ⟨259, true, (20341/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨236, true, (19261/200000)⟩, ⟨368, true, (92967/500000)⟩, ⟨16, true, (98079/1000000)⟩, ⟨149, true, (6447/40000)⟩, ⟨578, true, (94449/1000000)⟩, ⟨57, true, (47569/250000)⟩, ⟨59, true, (31443/250000)⟩, ⟨259, true, (20341/100000)⟩, ⟨247, true, (94351/500000)⟩, ⟨248, true, (127469/1000000)⟩, ⟨48, true, (51551/250000)⟩, ⟨358, true, (31767/200000)⟩, ⟨246, true, (101437/500000)⟩, ⟨234, true, (26291/200000)⟩, ⟨56, true, (6399/31250)⟩, ⟨15, true, (127339/1000000)⟩, ⟨568, true, (341549/1000000)⟩, ⟨469, true, (345999/1000000)⟩, ⟨148, true, (37727/125000)⟩, ⟨359, true, (75469/250000)⟩, ⟨129, true, (182579/500000)⟩, ⟨127, true, (356457/1000000)⟩, ⟨258, true, (187227/500000)⟩, ⟨125, true, (91239/200000)⟩, ⟨49, true, (380711/1000000)⟩, ⟨38, true, (36233/100000)⟩, ⟨37, true, (354657/1000000)⟩, ⟨34, true, (115147/250000)⟩, ⟨27, true, (61539/200000)⟩, ⟨25, true, (53237/125000)⟩, ⟨24, true, (42727/100000)⟩, ⟨124, true, (724547/1000000)⟩, ⟨35, true, (72521/100000)⟩, ⟨167, false, (160299/500000)⟩, ⟨279, false, (15031/40000)⟩, ⟨78, false, (397467/1000000)⟩, ⟨478, true, (14477/125000)⟩, ⟨267, true, (21451/200000)⟩, ⟨579, true, (28969/250000)⟩, ⟨468, true, (77381/500000)⟩, ⟨246, false, (359587/1000000)⟩, ⟨679, true, (142557/1000000)⟩, ⟨179, true, (6237/40000)⟩, ⟨678, true, (137629/1000000)⟩, ⟨567, true, (2773/25000)⟩, ⟨356, true, (96329/250000)⟩, ⟨467, true, (55221/500000)⟩, ⟨146, true, (193641/500000)⟩, ⟨235, true, (347699/1000000)⟩, ⟨14, true, (356199/1000000)⟩, ⟨347, true, (39641/250000)⟩, ⟨256, true, (66199/500000)⟩, ⟨17, true, (170199/1000000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 43, 44, 45, 46, 51, 52, 53, 56, 62, 64, 66, 67, 69, 70, 72, 74, 75, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 126, 127, 129, 130, 131, 132, 133, 134] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 74, [89, 17, 88, 47, 40], ⟨169, true, (11853/62500)⟩⟩, ⟨.polynomial 94, [79, 42, 47, 43, 34], ⟨479, true, (95067/1000000)⟩⟩, ⟨.polynomial 21, [33, 27, 20, 101, 11, 98, 75], ⟨128, true, (415317/1000000)⟩⟩, ⟨.polynomial 75, [80, 102, 23, 35, 10, 99, 66], ⟨39, true, (52429/125000)⟩⟩, ⟨.polynomial 76, [55, 29, 20, 103, 26, 99, 76], ⟨268, true, (34019/250000)⟩⟩, ⟨.polynomial 23, [53, 99, 89, 35, 95, 32, 74], ⟨237, true, (33793/200000)⟩⟩, ⟨.polynomial 24, [37, 98, 24, 103, 15, 8, 68], ⟨46, true, (69547/500000)⟩⟩, ⟨.polynomial 25, [25, 35, 4, 101, 16, 59, 72], ⟨78, true, (182393/1000000)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (182393/1000000)⟩, ⟨46, true, (69547/500000)⟩, ⟨237, true, (33793/200000)⟩, ⟨268, true, (34019/250000)⟩, ⟨39, true, (52429/125000)⟩, ⟨128, true, (415317/1000000)⟩, ⟨479, true, (95067/1000000)⟩, ⟨169, true, (11853/62500)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 95, [88, 34, 19, 102, 94, 13, 43], ⟨345, true, (41167/250000)⟩⟩, ⟨.polynomial 28, [58, 99, 87, 38, 103, 32, 75], ⟨17, true, (178551/1000000)⟩⟩, ⟨.polynomial 29, [3, 30, 27, 108, 34, 99, 75], ⟨69, true, (8809/62500)⟩⟩, ⟨.polynomial 30, [43, 99, 30, 108, 17, 11, 81], ⟨256, true, (67389/500000)⟩⟩, ⟨.polynomial 31, [31, 40, 18, 6, 8, 102, 84], ⟨279, true, (181907/1000000)⟩⟩, ⟨.polynomial 96, [90, 21, 16, 103, 92, 34, 47], ⟨145, true, (174809/1000000)⟩⟩, ⟨.polynomial 97, [61, 1, 60, 34, 92, 102, 78], ⟨167, true, (3133/20000)⟩⟩, ⟨.polynomial 98, [92, 15, 35, 60, 22, 98, 78], ⟨369, true, (214119/1000000)⟩⟩]
def state29 : List Endpoint := [⟨369, true, (214119/1000000)⟩, ⟨167, true, (3133/20000)⟩, ⟨145, true, (174809/1000000)⟩, ⟨279, true, (181907/1000000)⟩, ⟨256, true, (67389/500000)⟩, ⟨69, true, (8809/62500)⟩, ⟨17, true, (178551/1000000)⟩, ⟨345, true, (41167/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 99, [47, 98, 19, 10, 36, 66, 80], ⟨137, true, (200053/1000000)⟩⟩, ⟨.polynomial 33, [49, 53, 28, 111, 42, 98, 85], ⟨347, true, (82797/500000)⟩⟩, ⟨.polynomial 34, [49, 56, 21, 108, 38, 99, 82], ⟨157, true, (17433/100000)⟩⟩, ⟨.polynomial 78, [105, 21, 29, 102, 44, 66, 92], ⟨168, true, (214717/1000000)⟩⟩, ⟨.polynomial 40, [117, 9, 108], ⟨29, true, (10217/31250)⟩⟩, ⟨.polynomial 100, [93, 26, 105], ⟨37, false, (558601/1000000)⟩⟩, ⟨.polynomial 101, [117, 24, 105], ⟨13, true, (284079/1000000)⟩⟩, ⟨.polynomial 42, [118, 115, 24], ⟨38, true, (185967/500000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (185967/500000)⟩, ⟨13, true, (284079/1000000)⟩, ⟨37, false, (558601/1000000)⟩, ⟨29, true, (10217/31250)⟩, ⟨168, true, (214717/1000000)⟩, ⟨157, true, (17433/100000)⟩, ⟨347, true, (82797/500000)⟩, ⟨137, true, (200053/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 43, [119, 13, 8], ⟨39, true, (448063/1000000)⟩⟩, ⟨.polynomial 44, [119, 15, 103], ⟨14, true, (364551/1000000)⟩⟩, ⟨.polynomial 45, [31, 18, 30], ⟨58, true, (233559/500000)⟩⟩, ⟨.polynomial 46, [21, 117, 111], ⟨235, true, (70993/200000)⟩⟩, ⟨.polynomial 102, [28, 117, 111], ⟨123, true, (56461/200000)⟩⟩, ⟨.polynomial 103, [94, 37, 107], ⟨127, false, (558167/1000000)⟩⟩, ⟨.polynomial 79, [38, 17, 28], ⟨249, true, (116419/250000)⟩⟩, ⟨.polynomial 104, [120, 68, 16], ⟨127, true, (71381/200000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (71381/200000)⟩, ⟨249, true, (116419/250000)⟩, ⟨127, false, (558167/1000000)⟩, ⟨123, true, (56461/200000)⟩, ⟨235, true, (70993/200000)⟩, ⟨58, true, (233559/500000)⟩, ⟨14, true, (364551/1000000)⟩, ⟨39, true, (448063/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨127, true, (71381/200000)⟩, ⟨249, true, (116419/250000)⟩, ⟨127, false, (558167/1000000)⟩, ⟨123, true, (56461/200000)⟩, ⟨235, true, (70993/200000)⟩, ⟨58, true, (233559/500000)⟩, ⟨14, true, (364551/1000000)⟩, ⟨39, true, (448063/1000000)⟩, ⟨38, true, (185967/500000)⟩, ⟨13, true, (284079/1000000)⟩, ⟨37, false, (558601/1000000)⟩, ⟨29, true, (10217/31250)⟩, ⟨168, true, (214717/1000000)⟩, ⟨157, true, (17433/100000)⟩, ⟨347, true, (82797/500000)⟩, ⟨137, true, (200053/1000000)⟩, ⟨145, true, (174809/1000000)⟩, ⟨279, true, (181907/1000000)⟩, ⟨256, true, (67389/500000)⟩, ⟨69, true, (8809/62500)⟩, ⟨17, true, (178551/1000000)⟩, ⟨345, true, (41167/250000)⟩, ⟨78, true, (182393/1000000)⟩, ⟨46, true, (69547/500000)⟩, ⟨237, true, (33793/200000)⟩, ⟨268, true, (34019/250000)⟩, ⟨479, true, (95067/1000000)⟩, ⟨169, true, (11853/62500)⟩, ⟨236, true, (19261/200000)⟩, ⟨16, true, (98079/1000000)⟩, ⟨149, true, (6447/40000)⟩, ⟨578, true, (94449/1000000)⟩, ⟨57, true, (47569/250000)⟩, ⟨59, true, (31443/250000)⟩, ⟨247, true, (94351/500000)⟩, ⟨248, true, (127469/1000000)⟩, ⟨358, true, (31767/200000)⟩, ⟨246, true, (101437/500000)⟩, ⟨234, true, (26291/200000)⟩, ⟨56, true, (6399/31250)⟩, ⟨15, true, (127339/1000000)⟩, ⟨148, true, (37727/125000)⟩, ⟨359, true, (75469/250000)⟩, ⟨37, true, (354657/1000000)⟩, ⟨124, true, (724547/1000000)⟩, ⟨35, true, (72521/100000)⟩, ⟨478, true, (14477/125000)⟩, ⟨579, true, (28969/250000)⟩, ⟨468, true, (77381/500000)⟩, ⟨679, true, (142557/1000000)⟩, ⟨678, true, (137629/1000000)⟩, ⟨567, true, (2773/25000)⟩, ⟨467, true, (55221/500000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 43, 44, 45, 46, 47, 50, 51, 58, 63, 64, 68, 70, 71, 73, 75, 76, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 48, [89, 25, 12], ⟨128, true, (443793/1000000)⟩⟩, ⟨.polynomial 49, [90, 89, 28], ⟨129, true, (11739/31250)⟩⟩, ⟨.polynomial 50, [16, 84, 28], ⟨349, true, (353661/1000000)⟩⟩, ⟨.polynomial 105, [55, 29, 52], ⟨469, true, (174033/500000)⟩⟩, ⟨.polynomial 51, [17, 35, 80], ⟨158, true, (361779/1000000)⟩⟩, ⟨.polynomial 106, [56, 36, 55], ⟨568, true, (171499/500000)⟩⟩, ⟨.polynomial 107, [14, 16], ⟨378, true, (84421/500000)⟩⟩, ⟨.polynomial 108, [5, 9], ⟨179, true, (170687/1000000)⟩⟩]
def state32 : List Endpoint := [⟨179, true, (170687/1000000)⟩, ⟨378, true, (84421/500000)⟩, ⟨568, true, (171499/500000)⟩, ⟨158, true, (361779/1000000)⟩, ⟨469, true, (174033/500000)⟩, ⟨349, true, (353661/1000000)⟩, ⟨129, true, (11739/31250)⟩, ⟨128, true, (443793/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [50, 67], ⟨589, true, (2571/20000)⟩⟩, ⟨.polynomial 82, [50, 66], ⟨489, true, (7957/62500)⟩⟩, ⟨.polynomial 109, [26], ⟨134, false, (825191/1000000)⟩⟩, ⟨.polynomial 110, [32], ⟨135, false, (208833/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 37, 104, 108, 18, 56, 53], ⟨146, true, (197009/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 38, 105, 109, 107, 47, 59], ⟨467, true, (57119/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [89, 39, 106, 110, 34, 14, 90], ⟨167, true, (162723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 103, 34, 111, 60, 19, 57], ⟨356, true, (9783/25000)⟩⟩]
def state33 : List Endpoint := [⟨356, true, (9783/25000)⟩, ⟨167, true, (162723/1000000)⟩, ⟨467, true, (57119/500000)⟩, ⟨146, true, (197009/500000)⟩, ⟨135, false, (208833/250000)⟩, ⟨134, false, (825191/1000000)⟩, ⟨489, true, (7957/62500)⟩, ⟨589, true, (2571/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [90, 104, 35, 112, 59, 40, 98], ⟨367, true, (31979/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [91, 105, 36, 113, 49, 107, 64], ⟨567, true, (28583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [90, 2, 57, 113, 90], ⟨36, false, (245789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [91, 3, 58, 114, 91], ⟨56, false, (357557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [92, 4, 59, 115, 28, 56], ⟨368, true, (190427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [92, 0, 113, 116, 66, 26], ⟨56, true, (207127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [93, 1, 114, 117, 94, 58], ⟨356, false, (521789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [94, 2, 115, 118, 63, 108, 18], ⟨156, true, (47043/200000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (47043/200000)⟩, ⟨356, false, (521789/1000000)⟩, ⟨56, true, (207127/1000000)⟩, ⟨368, true, (190427/1000000)⟩, ⟨56, false, (357557/1000000)⟩, ⟨36, false, (245789/1000000)⟩, ⟨567, true, (28583/250000)⟩, ⟨367, true, (31979/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [95, 3, 116, 119, 57, 66, 15], ⟨569, true, (78423/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [94, 106, 57, 119, 117, 73, 19], ⟨678, true, (36117/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [93, 110, 116, 50, 37, 33, 59], ⟨79, true, (101697/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [93, 108, 117, 61, 115, 23, 2], ⟨679, true, (148457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [93, 15, 117, 65, 93], ⟨246, false, (352851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [94, 16, 118, 66, 94], ⟨126, false, (242977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [95, 17, 119, 67, 28, 60], ⟨169, true, (194079/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [92, 0, 119, 120, 75, 32], ⟨246, true, (205091/1000000)⟩⟩]
def state35 : List Endpoint := [⟨246, true, (205091/1000000)⟩, ⟨169, true, (194079/1000000)⟩, ⟨126, false, (242977/1000000)⟩, ⟨246, false, (352851/1000000)⟩, ⟨679, true, (148457/1000000)⟩, ⟨79, true, (101697/500000)⟩, ⟨678, true, (36117/250000)⟩, ⟨569, true, (78423/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [93, 1, 120, 121, 70, 119, 29], ⟨346, true, (46991/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [94, 2, 121, 122, 98, 63], ⟨146, false, (104531/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [95, 3, 122, 123, 69, 75, 24], ⟨468, true, (157437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [24, 113, 50, 49, 77, 114, 112], ⟨579, true, (5827/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [96, 62, 118, 50, 39, 80, 34], ⟨127, true, (182407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [97, 63, 119, 51, 65, 5, 125], ⟨267, true, (54329/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [26, 51, 53, 122, 124, 118, 79], ⟨478, true, (14531/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [16, 21, 22, 123, 111, 20], ⟨37, false, (551167/1000000)⟩⟩]
def state36 : List Endpoint := [⟨37, false, (551167/1000000)⟩, ⟨478, true, (14531/125000)⟩, ⟨267, true, (54329/500000)⟩, ⟨127, true, (182407/500000)⟩, ⟨579, true, (5827/50000)⟩, ⟨468, true, (157437/1000000)⟩, ⟨146, false, (104531/200000)⟩, ⟨346, true, (46991/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨37, false, (551167/1000000)⟩, ⟨478, true, (14531/125000)⟩, ⟨267, true, (54329/500000)⟩, ⟨127, true, (182407/500000)⟩, ⟨579, true, (5827/50000)⟩, ⟨468, true, (157437/1000000)⟩, ⟨146, false, (104531/200000)⟩, ⟨346, true, (46991/200000)⟩, ⟨246, true, (205091/1000000)⟩, ⟨169, true, (194079/1000000)⟩, ⟨126, false, (242977/1000000)⟩, ⟨246, false, (352851/1000000)⟩, ⟨679, true, (148457/1000000)⟩, ⟨79, true, (101697/500000)⟩, ⟨678, true, (36117/250000)⟩, ⟨156, true, (47043/200000)⟩, ⟨356, false, (521789/1000000)⟩, ⟨56, true, (207127/1000000)⟩, ⟨368, true, (190427/1000000)⟩, ⟨56, false, (357557/1000000)⟩, ⟨567, true, (28583/250000)⟩, ⟨367, true, (31979/200000)⟩, ⟨356, true, (9783/25000)⟩, ⟨167, true, (162723/1000000)⟩, ⟨467, true, (57119/500000)⟩, ⟨146, true, (197009/500000)⟩, ⟨135, false, (208833/250000)⟩, ⟨134, false, (825191/1000000)⟩, ⟨179, true, (170687/1000000)⟩, ⟨378, true, (84421/500000)⟩, ⟨568, true, (171499/500000)⟩, ⟨469, true, (174033/500000)⟩, ⟨129, true, (11739/31250)⟩, ⟨128, true, (443793/1000000)⟩, ⟨123, true, (56461/200000)⟩, ⟨235, true, (70993/200000)⟩, ⟨14, true, (364551/1000000)⟩, ⟨39, true, (448063/1000000)⟩, ⟨38, true, (185967/500000)⟩, ⟨13, true, (284079/1000000)⟩, ⟨157, true, (17433/100000)⟩, ⟨347, true, (82797/500000)⟩, ⟨145, true, (174809/1000000)⟩, ⟨279, true, (181907/1000000)⟩, ⟨256, true, (67389/500000)⟩, ⟨17, true, (178551/1000000)⟩, ⟨345, true, (41167/250000)⟩, ⟨78, true, (182393/1000000)⟩, ⟨46, true, (69547/500000)⟩, ⟨268, true, (34019/250000)⟩, ⟨16, true, (98079/1000000)⟩, ⟨149, true, (6447/40000)⟩, ⟨59, true, (31443/250000)⟩, ⟨248, true, (127469/1000000)⟩, ⟨358, true, (31767/200000)⟩, ⟨124, true, (724547/1000000)⟩, ⟨35, true, (72521/100000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 38, 39, 43, 44, 46, 47, 48, 49, 53, 54, 56, 57, 58, 60, 61, 62, 63, 65, 69, 70, 73, 75, 76, 84, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [16, 20, 21, 87, 56, 17], ⟨57, true, (195821/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [17, 21, 22, 88, 39, 73, 96], ⟨78, false, (383989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [18, 22, 23, 89, 18], ⟨367, false, (314457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [19, 23, 24, 90, 57, 33], ⟨578, true, (1499/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [10, 27, 28, 86, 59, 12], ⟨247, true, (194859/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [11, 28, 29, 87, 74, 15], ⟨127, false, (68761/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [12, 29, 30, 88, 59, 39, 55], ⟨278, true, (9907/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [13, 30, 31, 89, 75, 39, 98], ⟨279, false, (72287/200000)⟩⟩]
def state37 : List Endpoint := [⟨279, false, (72287/200000)⟩, ⟨278, true, (9907/50000)⟩, ⟨127, false, (68761/125000)⟩, ⟨247, true, (194859/1000000)⟩, ⟨578, true, (1499/15625)⟩, ⟨367, false, (314457/1000000)⟩, ⟨78, false, (383989/1000000)⟩, ⟨57, true, (195821/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [14, 31, 32, 90, 59, 39], ⟨479, true, (48581/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [15, 32, 33, 91, 15], ⟨167, false, (315417/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [72, 90, 6, 50, 66, 49, 48], ⟨37, true, (365457/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [73, 91, 7, 51, 28, 61, 106], ⟨67, true, (54517/500000)⟩⟩, ⟨.polynomial 57, [0, 32], ⟨35, true, (91277/125000)⟩⟩, ⟨.polynomial 58, [15, 37], ⟨124, true, (364873/500000)⟩⟩, ⟨.polynomial 83, [113, 62, 22], ⟨24, true, (87437/200000)⟩⟩, ⟨.polynomial 59, [114, 32, 59], ⟨25, true, (86981/200000)⟩⟩]
def state38 : List Endpoint := [⟨25, true, (86981/200000)⟩, ⟨24, true, (87437/200000)⟩, ⟨124, true, (364873/500000)⟩, ⟨35, true, (91277/125000)⟩, ⟨67, true, (54517/500000)⟩, ⟨37, true, (365457/1000000)⟩, ⟨167, false, (315417/1000000)⟩, ⟨479, true, (48581/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [115, 4, 18], ⟨27, true, (77673/250000)⟩⟩, ⟨.polynomial 61, [115, 65, 24], ⟨34, true, (467049/1000000)⟩⟩, ⟨.polynomial 0, [116, 113, 36], ⟨38, true, (376427/1000000)⟩⟩, ⟨.polynomial 63, [116, 32, 10], ⟨49, true, (98389/250000)⟩⟩, ⟨.polynomial 85, [19, 67, 16], ⟨58, true, (9483/20000)⟩⟩, ⟨.polynomial 86, [16, 64, 12], ⟨249, true, (59241/125000)⟩⟩, ⟨.polynomial 65, [66, 114, 37], ⟨125, true, (462993/1000000)⟩⟩, ⟨.polynomial 66, [116, 16, 19], ⟨258, true, (96769/250000)⟩⟩]
def state39 : List Endpoint := [⟨258, true, (96769/250000)⟩, ⟨125, true, (462993/1000000)⟩, ⟨249, true, (59241/125000)⟩, ⟨58, true, (9483/20000)⟩, ⟨49, true, (98389/250000)⟩, ⟨38, true, (376427/1000000)⟩, ⟨34, true, (467049/1000000)⟩, ⟨27, true, (77673/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 2, [116, 115, 33], ⟨129, true, (380079/1000000)⟩⟩, ⟨.polynomial 67, [112, 110, 29], ⟨359, true, (15127/50000)⟩⟩, ⟨.polynomial 68, [108, 27, 106], ⟨148, true, (37781/125000)⟩⟩, ⟨.polynomial 69, [51, 18, 39], ⟨469, true, (359857/1000000)⟩⟩, ⟨.polynomial 70, [48, 24, 42], ⟨568, true, (22171/62500)⟩⟩, ⟨.polynomial 3, [16, 125, 68, 81, 103], ⟨15, true, (129779/1000000)⟩⟩, ⟨.polynomial 4, [17, 125, 128, 9, 105], ⟨56, true, (104609/500000)⟩⟩, ⟨.polynomial 5, [65, 84, 125, 17, 97], ⟨234, true, (8363/62500)⟩⟩]
def state40 : List Endpoint := [⟨234, true, (8363/62500)⟩, ⟨56, true, (104609/500000)⟩, ⟨15, true, (129779/1000000)⟩, ⟨568, true, (22171/62500)⟩, ⟨469, true, (359857/1000000)⟩, ⟨148, true, (37781/125000)⟩, ⟨359, true, (15127/50000)⟩, ⟨129, true, (380079/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 7, [18, 123, 10, 124, 97], ⟨246, true, (207409/1000000)⟩⟩, ⟨.polynomial 9, [20, 122, 14, 79, 110], ⟨358, true, (41351/250000)⟩⟩, ⟨.polynomial 88, [19, 7, 70, 87, 103], ⟨48, true, (10633/50000)⟩⟩, ⟨.polynomial 13, [3, 8, 21, 124, 62], ⟨248, true, (131253/1000000)⟩⟩, ⟨.polynomial 71, [22, 60, 3, 118, 42], ⟨247, true, (24551/125000)⟩⟩, ⟨.polynomial 90, [21, 11, 89, 72, 113], ⟨259, true, (104659/500000)⟩⟩, ⟨.polynomial 15, [25, 119, 8, 12, 64], ⟨59, true, (1283/10000)⟩⟩, ⟨.polynomial 72, [26, 59, 8, 126, 55], ⟨57, true, (197291/1000000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (197291/1000000)⟩, ⟨59, true, (1283/10000)⟩, ⟨259, true, (104659/500000)⟩, ⟨247, true, (24551/125000)⟩, ⟨248, true, (131253/1000000)⟩, ⟨48, true, (10633/50000)⟩, ⟨358, true, (41351/250000)⟩, ⟨246, true, (207409/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨57, true, (197291/1000000)⟩, ⟨59, true, (1283/10000)⟩, ⟨259, true, (104659/500000)⟩, ⟨247, true, (24551/125000)⟩, ⟨248, true, (131253/1000000)⟩, ⟨48, true, (10633/50000)⟩, ⟨358, true, (41351/250000)⟩, ⟨246, true, (207409/1000000)⟩, ⟨56, true, (104609/500000)⟩, ⟨568, true, (22171/62500)⟩, ⟨469, true, (359857/1000000)⟩, ⟨148, true, (37781/125000)⟩, ⟨359, true, (15127/50000)⟩, ⟨129, true, (380079/1000000)⟩, ⟨258, true, (96769/250000)⟩, ⟨125, true, (462993/1000000)⟩, ⟨49, true, (98389/250000)⟩, ⟨38, true, (376427/1000000)⟩, ⟨34, true, (467049/1000000)⟩, ⟨27, true, (77673/250000)⟩, ⟨25, true, (86981/200000)⟩, ⟨24, true, (87437/200000)⟩, ⟨124, true, (364873/500000)⟩, ⟨35, true, (91277/125000)⟩, ⟨37, true, (365457/1000000)⟩, ⟨167, false, (315417/1000000)⟩, ⟨279, false, (72287/200000)⟩, ⟨127, false, (68761/125000)⟩, ⟨367, false, (314457/1000000)⟩, ⟨78, false, (383989/1000000)⟩, ⟨37, false, (551167/1000000)⟩, ⟨478, true, (14531/125000)⟩, ⟨267, true, (54329/500000)⟩, ⟨127, true, (182407/500000)⟩, ⟨579, true, (5827/50000)⟩, ⟨468, true, (157437/1000000)⟩, ⟨246, false, (352851/1000000)⟩, ⟨679, true, (148457/1000000)⟩, ⟨678, true, (36117/250000)⟩, ⟨56, false, (357557/1000000)⟩, ⟨567, true, (28583/250000)⟩, ⟨356, true, (9783/25000)⟩, ⟨467, true, (57119/500000)⟩, ⟨146, true, (197009/500000)⟩, ⟨179, true, (170687/1000000)⟩, ⟨378, true, (84421/500000)⟩, ⟨128, true, (443793/1000000)⟩, ⟨235, true, (70993/200000)⟩, ⟨14, true, (364551/1000000)⟩, ⟨39, true, (448063/1000000)⟩, ⟨157, true, (17433/100000)⟩, ⟨347, true, (82797/500000)⟩, ⟨145, true, (174809/1000000)⟩, ⟨256, true, (67389/500000)⟩, ⟨17, true, (178551/1000000)⟩, ⟨46, true, (69547/500000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 34, 37, 38, 40, 41, 42, 43, 44, 45, 51, 52, 54, 59, 60, 62, 64, 65, 68, 69, 73, 75, 76, 77, 80, 81, 82, 84, 85, 88, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 111, [15, 43, 91, 52, 68], ⟨156, true, (118283/500000)⟩⟩, ⟨.polynomial 19, [23, 81, 14, 53, 67], ⟨149, true, (85297/500000)⟩⟩, ⟨.polynomial 92, [99, 45, 57, 87, 59], ⟨16, true, (49947/500000)⟩⟩, ⟨.polynomial 73, [100, 12, 97, 44, 42], ⟨368, true, (194047/1000000)⟩⟩, ⟨.polynomial 93, [57, 89, 95, 45, 60], ⟨236, true, (12233/125000)⟩⟩, ⟨.polynomial 74, [96, 15, 95, 48, 41], ⟨169, true, (24837/125000)⟩⟩, ⟨.polynomial 112, [92, 44, 51, 46, 34], ⟨578, true, (52057/500000)⟩⟩, ⟨.polynomial 113, [88, 47, 49, 57, 32], ⟨457, true, (96849/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (96849/1000000)⟩, ⟨578, true, (52057/500000)⟩, ⟨169, true, (24837/125000)⟩, ⟨236, true, (12233/125000)⟩, ⟨368, true, (194047/1000000)⟩, ⟨16, true, (49947/500000)⟩, ⟨149, true, (85297/500000)⟩, ⟨156, true, (118283/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 94, [89, 45, 50, 52, 33], ⟨479, true, (105591/1000000)⟩⟩, ⟨.polynomial 76, [62, 26, 18, 109, 23, 106, 84], ⟨268, true, (142209/1000000)⟩⟩, ⟨.polynomial 23, [57, 106, 96, 31, 102, 28, 82], ⟨237, true, (86099/500000)⟩⟩, ⟨.polynomial 24, [33, 105, 22, 109, 15, 8, 76], ⟨46, true, (70277/500000)⟩⟩, ⟨.polynomial 25, [23, 31, 58, 108, 16, 66, 80], ⟨78, true, (37771/200000)⟩⟩, ⟨.polynomial 95, [96, 37, 19, 109, 101, 13, 42], ⟨345, true, (88177/500000)⟩⟩, ⟨.polynomial 28, [62, 106, 95, 34, 110, 29, 83], ⟨17, true, (91017/500000)⟩⟩, ⟨.polynomial 29, [3, 28, 25, 114, 31, 106, 83], ⟨69, true, (147033/1000000)⟩⟩]
def state43 : List Endpoint := [⟨69, true, (147033/1000000)⟩, ⟨17, true, (91017/500000)⟩, ⟨345, true, (88177/500000)⟩, ⟨78, true, (37771/200000)⟩, ⟨46, true, (70277/500000)⟩, ⟨237, true, (86099/500000)⟩, ⟨268, true, (142209/1000000)⟩, ⟨479, true, (105591/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [39, 106, 28, 114, 17, 11, 89], ⟨256, true, (67997/500000)⟩⟩, ⟨.polynomial 31, [29, 36, 18, 6, 66, 109, 92], ⟨279, true, (18739/100000)⟩⟩, ⟨.polynomial 96, [98, 21, 16, 110, 100, 51, 44], ⟨145, true, (188301/1000000)⟩⟩, ⟨.polynomial 97, [62, 1, 61, 32, 100, 109, 86], ⟨167, true, (33029/200000)⟩⟩, ⟨.polynomial 114, [42, 16, 31, 15, 24, 105, 85], ⟨346, true, (59073/250000)⟩⟩, ⟨.polynomial 98, [101, 16, 34, 62, 23, 106, 87], ⟨369, true, (112601/500000)⟩⟩, ⟨.polynomial 99, [44, 106, 20, 11, 35, 73, 89], ⟨137, true, (105053/500000)⟩⟩, ⟨.polynomial 33, [46, 54, 29, 119, 40, 15, 94], ⟨347, true, (10683/62500)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (10683/62500)⟩, ⟨137, true, (105053/500000)⟩, ⟨369, true, (112601/500000)⟩, ⟨346, true, (59073/250000)⟩, ⟨167, true, (33029/200000)⟩, ⟨145, true, (188301/1000000)⟩, ⟨279, true, (18739/100000)⟩, ⟨256, true, (67997/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [46, 58, 22, 116, 37, 16, 91], ⟨157, true, (45161/250000)⟩⟩, ⟨.polynomial 78, [113, 22, 30, 110, 42, 68, 101], ⟨168, true, (225877/1000000)⟩⟩, ⟨.polynomial 40, [124, 10, 116], ⟨29, true, (333033/1000000)⟩⟩, ⟨.polynomial 115, [124, 15, 6], ⟨34, true, (234923/500000)⟩⟩, ⟨.polynomial 101, [125, 25, 113], ⟨13, true, (142947/500000)⟩⟩, ⟨.polynomial 42, [126, 123, 25], ⟨38, true, (380047/1000000)⟩⟩, ⟨.polynomial 43, [127, 14, 8], ⟨39, true, (93047/200000)⟩⟩, ⟨.polynomial 44, [127, 16, 112], ⟨14, true, (184017/500000)⟩⟩]
def state45 : List Endpoint := [⟨14, true, (184017/500000)⟩, ⟨39, true, (93047/200000)⟩, ⟨38, true, (380047/1000000)⟩, ⟨13, true, (142947/500000)⟩, ⟨34, true, (234923/500000)⟩, ⟨29, true, (333033/1000000)⟩, ⟨168, true, (225877/1000000)⟩, ⟨157, true, (45161/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨14, true, (184017/500000)⟩, ⟨39, true, (93047/200000)⟩, ⟨38, true, (380047/1000000)⟩, ⟨13, true, (142947/500000)⟩, ⟨34, true, (234923/500000)⟩, ⟨29, true, (333033/1000000)⟩, ⟨168, true, (225877/1000000)⟩, ⟨157, true, (45161/250000)⟩, ⟨347, true, (10683/62500)⟩, ⟨137, true, (105053/500000)⟩, ⟨167, true, (33029/200000)⟩, ⟨145, true, (188301/1000000)⟩, ⟨279, true, (18739/100000)⟩, ⟨256, true, (67997/500000)⟩, ⟨69, true, (147033/1000000)⟩, ⟨17, true, (91017/500000)⟩, ⟨345, true, (88177/500000)⟩, ⟨78, true, (37771/200000)⟩, ⟨46, true, (70277/500000)⟩, ⟨237, true, (86099/500000)⟩, ⟨268, true, (142209/1000000)⟩, ⟨479, true, (105591/1000000)⟩, ⟨457, true, (96849/1000000)⟩, ⟨578, true, (52057/500000)⟩, ⟨169, true, (24837/125000)⟩, ⟨236, true, (12233/125000)⟩, ⟨16, true, (49947/500000)⟩, ⟨149, true, (85297/500000)⟩, ⟨156, true, (118283/500000)⟩, ⟨57, true, (197291/1000000)⟩, ⟨59, true, (1283/10000)⟩, ⟨247, true, (24551/125000)⟩, ⟨248, true, (131253/1000000)⟩, ⟨358, true, (41351/250000)⟩, ⟨246, true, (207409/1000000)⟩, ⟨56, true, (104609/500000)⟩, ⟨148, true, (37781/125000)⟩, ⟨359, true, (15127/50000)⟩, ⟨124, true, (364873/500000)⟩, ⟨35, true, (91277/125000)⟩, ⟨37, true, (365457/1000000)⟩, ⟨127, false, (68761/125000)⟩, ⟨37, false, (551167/1000000)⟩, ⟨478, true, (14531/125000)⟩, ⟨267, true, (54329/500000)⟩, ⟨579, true, (5827/50000)⟩, ⟨468, true, (157437/1000000)⟩, ⟨679, true, (148457/1000000)⟩, ⟨678, true, (36117/250000)⟩, ⟨567, true, (28583/250000)⟩, ⟨467, true, (57119/500000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨235, false, (19599/31250)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 43, 44, 54, 55, 56, 59, 62, 63, 64, 66, 67, 69, 70, 72, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [29, 17, 23], ⟨58, true, (24513/50000)⟩⟩, ⟨.polynomial 46, [20, 88, 82], ⟨235, true, (179099/500000)⟩⟩, ⟨.polynomial 102, [27, 88, 82], ⟨123, true, (35483/125000)⟩⟩, ⟨.polynomial 79, [34, 15, 24], ⟨249, true, (489389/1000000)⟩⟩, ⟨.polynomial 116, [17, 90, 32], ⟨125, true, (11639/25000)⟩⟩, ⟨.polynomial 104, [91, 49, 15], ⟨127, true, (366803/1000000)⟩⟩, ⟨.polynomial 48, [92, 26, 12], ⟨128, true, (230543/500000)⟩⟩, ⟨.polynomial 49, [93, 92, 31], ⟨129, true, (48087/125000)⟩⟩]
def state46 : List Endpoint := [⟨129, true, (48087/125000)⟩, ⟨128, true, (230543/500000)⟩, ⟨127, true, (366803/1000000)⟩, ⟨125, true, (11639/25000)⟩, ⟨249, true, (489389/1000000)⟩, ⟨123, true, (35483/125000)⟩, ⟨235, true, (179099/500000)⟩, ⟨58, true, (24513/50000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 105, [58, 29, 55], ⟨469, true, (184143/500000)⟩⟩, ⟨.polynomial 106, [58, 32, 57], ⟨568, true, (181457/500000)⟩⟩, ⟨.polynomial 107, [12, 52], ⟨378, true, (175287/1000000)⟩⟩, ⟨.polynomial 108, [3, 52], ⟨179, true, (177837/1000000)⟩⟩, ⟨.polynomial 53, [49, 69], ⟨589, true, (2013/15625)⟩⟩, ⟨.polynomial 82, [49, 68], ⟨489, true, (63747/500000)⟩⟩, ⟨.polynomial 109, [25], ⟨134, false, (811699/1000000)⟩⟩, ⟨.polynomial 110, [31], ⟨135, false, (411823/500000)⟩⟩]
def state47 : List Endpoint := [⟨135, false, (411823/500000)⟩, ⟨134, false, (811699/1000000)⟩, ⟨489, true, (63747/500000)⟩, ⟨589, true, (2013/15625)⟩, ⟨179, true, (177837/1000000)⟩, ⟨378, true, (175287/1000000)⟩, ⟨568, true, (181457/500000)⟩, ⟨469, true, (184143/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 36, 105, 109, 16, 54, 52], ⟨146, true, (396881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 37, 106, 110, 108, 48, 60], ⟨467, true, (7231/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 38, 107, 111, 33, 12, 92], ⟨167, true, (83231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [91, 104, 33, 112, 58, 17, 56], ⟨356, true, (197047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [92, 105, 34, 113, 60, 39, 99], ⟨367, true, (163603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [93, 106, 35, 114, 50, 108, 66], ⟨567, true, (23139/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [92, 2, 57, 114, 92], ⟨36, false, (47713/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [93, 3, 58, 115, 93], ⟨56, false, (354783/1000000)⟩⟩]
def state48 : List Endpoint := [⟨56, false, (354783/1000000)⟩, ⟨36, false, (47713/200000)⟩, ⟨567, true, (23139/200000)⟩, ⟨367, true, (163603/1000000)⟩, ⟨356, true, (197047/500000)⟩, ⟨167, true, (83231/500000)⟩, ⟨467, true, (7231/62500)⟩, ⟨146, true, (396881/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [94, 4, 59, 116, 28, 40], ⟨346, true, (119711/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [95, 5, 60, 117, 27, 58], ⟨368, true, (12261/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [95, 0, 115, 118, 65, 25], ⟨56, true, (13251/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [96, 1, 116, 119, 97, 60], ⟨356, false, (65081/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [97, 2, 117, 120, 58, 65, 15], ⟨569, true, (7933/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [96, 51, 58, 120, 118, 75, 19], ⟨678, true, (29721/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [95, 111, 117, 49, 35, 31, 60], ⟨79, true, (208621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [95, 53, 118, 62, 116, 22, 2], ⟨679, true, (9543/62500)⟩⟩]
def state49 : List Endpoint := [⟨679, true, (9543/62500)⟩, ⟨79, true, (208621/1000000)⟩, ⟨678, true, (29721/200000)⟩, ⟨569, true, (7933/50000)⟩, ⟨356, false, (65081/125000)⟩, ⟨56, true, (13251/62500)⟩, ⟨368, true, (12261/62500)⟩, ⟨346, true, (119711/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [95, 15, 118, 66, 95], ⟨246, false, (87497/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [96, 16, 119, 67, 96], ⟨126, false, (235579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [97, 17, 120, 68, 29, 45], ⟨156, true, (240851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [98, 18, 121, 69, 27, 62], ⟨169, true, (100339/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [95, 0, 121, 122, 74, 32], ⟨246, true, (210073/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [96, 1, 122, 123, 100, 64], ⟨146, false, (65129/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [97, 2, 123, 124, 70, 74, 24], ⟨468, true, (39751/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [24, 115, 48, 47, 76, 116, 114], ⟨579, true, (117007/1000000)⟩⟩]
def state50 : List Endpoint := [⟨579, true, (117007/1000000)⟩, ⟨468, true, (39751/250000)⟩, ⟨146, false, (65129/125000)⟩, ⟨246, true, (210073/1000000)⟩, ⟨169, true, (100339/500000)⟩, ⟨156, true, (240851/1000000)⟩, ⟨126, false, (235579/1000000)⟩, ⟨246, false, (87497/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨579, true, (117007/1000000)⟩, ⟨468, true, (39751/250000)⟩, ⟨146, false, (65129/125000)⟩, ⟨246, true, (210073/1000000)⟩, ⟨169, true, (100339/500000)⟩, ⟨156, true, (240851/1000000)⟩, ⟨126, false, (235579/1000000)⟩, ⟨246, false, (87497/250000)⟩, ⟨679, true, (9543/62500)⟩, ⟨79, true, (208621/1000000)⟩, ⟨678, true, (29721/200000)⟩, ⟨356, false, (65081/125000)⟩, ⟨56, true, (13251/62500)⟩, ⟨368, true, (12261/62500)⟩, ⟨346, true, (119711/500000)⟩, ⟨56, false, (354783/1000000)⟩, ⟨36, false, (47713/200000)⟩, ⟨567, true, (23139/200000)⟩, ⟨367, true, (163603/1000000)⟩, ⟨356, true, (197047/500000)⟩, ⟨167, true, (83231/500000)⟩, ⟨467, true, (7231/62500)⟩, ⟨146, true, (396881/1000000)⟩, ⟨135, false, (411823/500000)⟩, ⟨134, false, (811699/1000000)⟩, ⟨179, true, (177837/1000000)⟩, ⟨378, true, (175287/1000000)⟩, ⟨129, true, (48087/125000)⟩, ⟨128, true, (230543/500000)⟩, ⟨123, true, (35483/125000)⟩, ⟨235, true, (179099/500000)⟩, ⟨14, true, (184017/500000)⟩, ⟨39, true, (93047/200000)⟩, ⟨38, true, (380047/1000000)⟩, ⟨13, true, (142947/500000)⟩, ⟨157, true, (45161/250000)⟩, ⟨347, true, (10683/62500)⟩, ⟨137, true, (105053/500000)⟩, ⟨145, true, (188301/1000000)⟩, ⟨279, true, (18739/100000)⟩, ⟨256, true, (67997/500000)⟩, ⟨17, true, (91017/500000)⟩, ⟨345, true, (88177/500000)⟩, ⟨78, true, (37771/200000)⟩, ⟨46, true, (70277/500000)⟩, ⟨268, true, (142209/1000000)⟩, ⟨479, true, (105591/1000000)⟩, ⟨578, true, (52057/500000)⟩, ⟨236, true, (12233/125000)⟩, ⟨16, true, (49947/500000)⟩, ⟨59, true, (1283/10000)⟩, ⟨248, true, (131253/1000000)⟩, ⟨148, true, (37781/125000)⟩, ⟨124, true, (364873/500000)⟩, ⟨35, true, (91277/125000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 37, 38, 40, 41, 42, 43, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 60, 61, 63, 65, 66, 70, 72, 76, 78, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [62, 46, 82, 36, 29, 53, 27], ⟨127, true, (369459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [63, 47, 83, 37, 49, 4, 89], ⟨267, true, (13703/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [25, 37, 39, 86, 88, 83, 54], ⟨478, true, (58313/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [14, 20, 21, 87, 76, 19], ⟨37, false, (109407/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [15, 21, 22, 88, 58, 16], ⟨57, true, (100067/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [16, 22, 23, 89, 38, 74, 97], ⟨78, false, (378207/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [17, 23, 24, 90, 17], ⟨367, false, (311953/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 27, 28, 86, 60, 10], ⟨247, true, (199537/1000000)⟩⟩]
def state51 : List Endpoint := [⟨247, true, (199537/1000000)⟩, ⟨367, false, (311953/1000000)⟩, ⟨78, false, (378207/1000000)⟩, ⟨57, true, (100067/500000)⟩, ⟨37, false, (109407/200000)⟩, ⟨478, true, (58313/500000)⟩, ⟨267, true, (13703/125000)⟩, ⟨127, true, (369459/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [10, 28, 29, 87, 75, 14], ⟨127, false, (272757/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [11, 29, 30, 88, 60, 37, 54], ⟨278, true, (12903/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [12, 30, 31, 89, 76, 37, 98], ⟨279, false, (354993/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [13, 31, 32, 90, 13], ⟨167, false, (19521/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [72, 89, 59, 47, 66, 46, 45], ⟨37, true, (74029/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [73, 90, 60, 48, 25, 62, 105], ⟨67, true, (110023/1000000)⟩⟩, ⟨.polynomial 57, [0, 31], ⟨35, true, (91571/125000)⟩⟩, ⟨.polynomial 58, [13, 36], ⟨124, true, (73217/100000)⟩⟩]
def state52 : List Endpoint := [⟨124, true, (73217/100000)⟩, ⟨35, true, (91571/125000)⟩, ⟨67, true, (110023/1000000)⟩, ⟨37, true, (74029/200000)⟩, ⟨167, false, (19521/62500)⟩, ⟨279, false, (354993/1000000)⟩, ⟨278, true, (12903/62500)⟩, ⟨127, false, (272757/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [112, 60, 19], ⟨24, true, (443627/1000000)⟩⟩, ⟨.polynomial 59, [113, 29, 57], ⟨25, true, (44101/100000)⟩⟩, ⟨.polynomial 60, [114, 4, 16], ⟨27, true, (312647/1000000)⟩⟩, ⟨.polynomial 61, [114, 63, 33], ⟨34, true, (29561/62500)⟩⟩, ⟨.polynomial 0, [115, 112, 33], ⟨38, true, (11943/31250)⟩⟩, ⟨.polynomial 63, [115, 30, 67], ⟨49, true, (101803/250000)⟩⟩, ⟨.polynomial 85, [17, 65, 69], ⟨58, true, (493103/1000000)⟩⟩, ⟨.polynomial 86, [15, 62, 69], ⟨249, true, (246259/500000)⟩⟩]
def state53 : List Endpoint := [⟨249, true, (246259/500000)⟩, ⟨58, true, (493103/1000000)⟩, ⟨49, true, (101803/250000)⟩, ⟨38, true, (11943/31250)⟩, ⟨34, true, (29561/62500)⟩, ⟨27, true, (312647/1000000)⟩, ⟨25, true, (44101/100000)⟩, ⟨24, true, (443627/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 65, [64, 113, 29], ⟨125, true, (93969/200000)⟩⟩, ⟨.polynomial 66, [115, 15, 72], ⟨258, true, (201781/500000)⟩⟩, ⟨.polynomial 2, [115, 114, 30], ⟨129, true, (193339/500000)⟩⟩, ⟨.polynomial 67, [111, 109, 27], ⟨359, true, (303007/1000000)⟩⟩, ⟨.polynomial 68, [107, 25, 105], ⟨148, true, (151313/500000)⟩⟩, ⟨.polynomial 69, [50, 75, 37], ⟨469, true, (14959/40000)⟩⟩, ⟨.polynomial 70, [47, 77, 40], ⟨568, true, (184207/500000)⟩⟩, ⟨.polynomial 3, [16, 124, 65, 81, 102], ⟨15, true, (32811/250000)⟩⟩]
def state54 : List Endpoint := [⟨15, true, (32811/250000)⟩, ⟨568, true, (184207/500000)⟩, ⟨469, true, (14959/40000)⟩, ⟨148, true, (151313/500000)⟩, ⟨359, true, (303007/1000000)⟩, ⟨129, true, (193339/500000)⟩, ⟨258, true, (201781/500000)⟩, ⟨125, true, (93969/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 4, [17, 124, 127, 9, 104], ⟨56, true, (212919/1000000)⟩⟩, ⟨.polynomial 5, [62, 84, 124, 17, 97], ⟨234, true, (135739/1000000)⟩⟩, ⟨.polynomial 7, [18, 122, 10, 123, 97], ⟨246, true, (21103/100000)⟩⟩, ⟨.polynomial 9, [20, 121, 14, 77, 109], ⟨358, true, (6903/40000)⟩⟩, ⟨.polynomial 13, [2, 7, 20, 122, 60], ⟨248, true, (26899/200000)⟩⟩, ⟨.polynomial 71, [21, 58, 2, 116, 39], ⟨247, true, (100123/500000)⟩⟩, ⟨.polynomial 90, [20, 10, 88, 68, 111], ⟨259, true, (53329/250000)⟩⟩, ⟨.polynomial 15, [24, 117, 7, 11, 62], ⟨59, true, (65499/500000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (65499/500000)⟩, ⟨259, true, (53329/250000)⟩, ⟨247, true, (100123/500000)⟩, ⟨248, true, (26899/200000)⟩, ⟨358, true, (6903/40000)⟩, ⟨246, true, (21103/100000)⟩, ⟨234, true, (135739/1000000)⟩, ⟨56, true, (212919/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨59, true, (65499/500000)⟩, ⟨259, true, (53329/250000)⟩, ⟨247, true, (100123/500000)⟩, ⟨248, true, (26899/200000)⟩, ⟨358, true, (6903/40000)⟩, ⟨246, true, (21103/100000)⟩, ⟨234, true, (135739/1000000)⟩, ⟨56, true, (212919/1000000)⟩, ⟨15, true, (32811/250000)⟩, ⟨568, true, (184207/500000)⟩, ⟨469, true, (14959/40000)⟩, ⟨148, true, (151313/500000)⟩, ⟨359, true, (303007/1000000)⟩, ⟨129, true, (193339/500000)⟩, ⟨258, true, (201781/500000)⟩, ⟨125, true, (93969/200000)⟩, ⟨49, true, (101803/250000)⟩, ⟨38, true, (11943/31250)⟩, ⟨34, true, (29561/62500)⟩, ⟨27, true, (312647/1000000)⟩, ⟨25, true, (44101/100000)⟩, ⟨24, true, (443627/1000000)⟩, ⟨124, true, (73217/100000)⟩, ⟨35, true, (91571/125000)⟩, ⟨37, true, (74029/200000)⟩, ⟨167, false, (19521/62500)⟩, ⟨279, false, (354993/1000000)⟩, ⟨127, false, (272757/500000)⟩, ⟨367, false, (311953/1000000)⟩, ⟨78, false, (378207/1000000)⟩, ⟨37, false, (109407/200000)⟩, ⟨478, true, (58313/500000)⟩, ⟨127, true, (369459/1000000)⟩, ⟨579, true, (117007/1000000)⟩, ⟨468, true, (39751/250000)⟩, ⟨246, false, (87497/250000)⟩, ⟨679, true, (9543/62500)⟩, ⟨678, true, (29721/200000)⟩, ⟨356, false, (65081/125000)⟩, ⟨56, false, (354783/1000000)⟩, ⟨567, true, (23139/200000)⟩, ⟨356, true, (197047/500000)⟩, ⟨467, true, (7231/62500)⟩, ⟨146, true, (396881/1000000)⟩, ⟨135, false, (411823/500000)⟩, ⟨134, false, (811699/1000000)⟩, ⟨179, true, (177837/1000000)⟩, ⟨378, true, (175287/1000000)⟩, ⟨128, true, (230543/500000)⟩, ⟨123, true, (35483/125000)⟩, ⟨235, true, (179099/500000)⟩, ⟨14, true, (184017/500000)⟩, ⟨39, true, (93047/200000)⟩, ⟨13, true, (142947/500000)⟩, ⟨157, true, (45161/250000)⟩, ⟨347, true, (10683/62500)⟩, ⟨145, true, (188301/1000000)⟩, ⟨256, true, (67997/500000)⟩, ⟨17, true, (91017/500000)⟩, ⟨46, true, (70277/500000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 33, 34, 36, 37, 39, 40, 41, 47, 48, 50, 51, 55, 57, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 78, 80, 81, 84, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 72, [23, 40, 7, 89, 38], ⟨57, true, (100409/500000)⟩⟩, ⟨.polynomial 111, [16, 44, 95, 57, 73], ⟨156, true, (60719/250000)⟩⟩, ⟨.polynomial 19, [24, 85, 15, 58, 72], ⟨149, true, (44743/250000)⟩⟩, ⟨.polynomial 92, [103, 46, 62, 91, 64], ⟨16, true, (3147/31250)⟩⟩, ⟨.polynomial 73, [104, 13, 101, 45, 43], ⟨368, true, (199877/1000000)⟩⟩, ⟨.polynomial 93, [62, 93, 99, 46, 65], ⟨236, true, (98607/1000000)⟩⟩, ⟨.polynomial 74, [100, 16, 99, 49, 41], ⟨169, true, (102417/500000)⟩⟩, ⟨.polynomial 112, [96, 44, 54, 47, 35], ⟨578, true, (109311/1000000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (109311/1000000)⟩, ⟨169, true, (102417/500000)⟩, ⟨236, true, (98607/1000000)⟩, ⟨368, true, (199877/1000000)⟩, ⟨16, true, (3147/31250)⟩, ⟨149, true, (44743/250000)⟩, ⟨156, true, (60719/250000)⟩, ⟨57, true, (100409/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 113, [92, 48, 50, 62, 33], ⟨457, true, (101363/1000000)⟩⟩, ⟨.polynomial 94, [93, 45, 51, 55, 34], ⟨479, true, (55669/500000)⟩⟩, ⟨.polynomial 76, [67, 27, 19, 113, 24, 110, 88], ⟨268, true, (147013/1000000)⟩⟩, ⟨.polynomial 23, [61, 110, 100, 32, 106, 29, 86], ⟨237, true, (43583/250000)⟩⟩, ⟨.polynomial 24, [34, 109, 23, 113, 15, 8, 81], ⟨46, true, (141447/1000000)⟩⟩, ⟨.polynomial 25, [24, 32, 61, 112, 16, 71, 85], ⟨78, true, (192861/1000000)⟩⟩, ⟨.polynomial 95, [100, 38, 18, 113, 105, 13, 43], ⟨345, true, (182833/1000000)⟩⟩, ⟨.polynomial 28, [66, 110, 99, 35, 114, 30, 88], ⟨17, true, (36881/200000)⟩⟩]
def state57 : List Endpoint := [⟨17, true, (36881/200000)⟩, ⟨345, true, (182833/1000000)⟩, ⟨78, true, (192861/1000000)⟩, ⟨46, true, (141447/1000000)⟩, ⟨237, true, (43583/250000)⟩, ⟨268, true, (147013/1000000)⟩, ⟨479, true, (55669/500000)⟩, ⟨457, true, (101363/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 29, [3, 29, 26, 118, 32, 110, 88], ⟨69, true, (18953/125000)⟩⟩, ⟨.polynomial 30, [40, 110, 29, 118, 17, 11, 93], ⟨256, true, (68387/500000)⟩⟩, ⟨.polynomial 31, [30, 37, 18, 6, 70, 113, 96], ⟨279, true, (191047/1000000)⟩⟩, ⟨.polynomial 96, [102, 21, 16, 114, 104, 51, 45], ⟨145, true, (24517/125000)⟩⟩, ⟨.polynomial 97, [63, 1, 62, 33, 104, 113, 91], ⟨167, true, (4237/25000)⟩⟩, ⟨.polynomial 114, [43, 16, 32, 15, 24, 109, 90], ⟨346, true, (243123/1000000)⟩⟩, ⟨.polynomial 98, [105, 16, 35, 63, 23, 110, 92], ⟨369, true, (57601/250000)⟩⟩, ⟨.polynomial 99, [45, 110, 20, 11, 36, 78, 94], ⟨137, true, (108467/500000)⟩⟩]
def state58 : List Endpoint := [⟨137, true, (108467/500000)⟩, ⟨369, true, (57601/250000)⟩, ⟨346, true, (243123/1000000)⟩, ⟨167, true, (4237/25000)⟩, ⟨145, true, (24517/125000)⟩, ⟨279, true, (191047/1000000)⟩, ⟨256, true, (68387/500000)⟩, ⟨69, true, (18953/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 33, [47, 55, 28, 123, 41, 15, 98], ⟨347, true, (87651/500000)⟩⟩, ⟨.polynomial 34, [47, 58, 22, 120, 38, 16, 96], ⟨157, true, (185613/1000000)⟩⟩, ⟨.polynomial 117, [32, 108, 48, 73, 75, 57, 71], ⟨278, true, (4289/20000)⟩⟩, ⟨.polynomial 118, [50, 73, 35, 114, 80, 60, 71], ⟨79, true, (42721/200000)⟩⟩, ⟨.polynomial 115, [128, 15, 6], ⟨34, true, (47757/100000)⟩⟩, ⟨.polynomial 101, [129, 25, 117], ⟨13, true, (17919/62500)⟩⟩, ⟨.polynomial 42, [130, 127, 25], ⟨38, true, (385877/1000000)⟩⟩, ⟨.polynomial 43, [131, 14, 8], ⟨39, true, (118757/250000)⟩⟩]
def state59 : List Endpoint := [⟨39, true, (118757/250000)⟩, ⟨38, true, (385877/1000000)⟩, ⟨13, true, (17919/62500)⟩, ⟨34, true, (47757/100000)⟩, ⟨79, true, (42721/200000)⟩, ⟨278, true, (4289/20000)⟩, ⟨157, true, (185613/1000000)⟩, ⟨347, true, (87651/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨39, true, (118757/250000)⟩, ⟨38, true, (385877/1000000)⟩, ⟨13, true, (17919/62500)⟩, ⟨34, true, (47757/100000)⟩, ⟨79, true, (42721/200000)⟩, ⟨278, true, (4289/20000)⟩, ⟨157, true, (185613/1000000)⟩, ⟨347, true, (87651/500000)⟩, ⟨137, true, (108467/500000)⟩, ⟨167, true, (4237/25000)⟩, ⟨145, true, (24517/125000)⟩, ⟨279, true, (191047/1000000)⟩, ⟨256, true, (68387/500000)⟩, ⟨69, true, (18953/125000)⟩, ⟨17, true, (36881/200000)⟩, ⟨345, true, (182833/1000000)⟩, ⟨78, true, (192861/1000000)⟩, ⟨46, true, (141447/1000000)⟩, ⟨237, true, (43583/250000)⟩, ⟨268, true, (147013/1000000)⟩, ⟨479, true, (55669/500000)⟩, ⟨457, true, (101363/1000000)⟩, ⟨578, true, (109311/1000000)⟩, ⟨169, true, (102417/500000)⟩, ⟨236, true, (98607/1000000)⟩, ⟨16, true, (3147/31250)⟩, ⟨149, true, (44743/250000)⟩, ⟨156, true, (60719/250000)⟩, ⟨57, true, (100409/500000)⟩, ⟨59, true, (65499/500000)⟩, ⟨247, true, (100123/500000)⟩, ⟨248, true, (26899/200000)⟩, ⟨358, true, (6903/40000)⟩, ⟨246, true, (21103/100000)⟩, ⟨56, true, (212919/1000000)⟩, ⟨148, true, (151313/500000)⟩, ⟨359, true, (303007/1000000)⟩, ⟨124, true, (73217/100000)⟩, ⟨35, true, (91571/125000)⟩, ⟨37, true, (74029/200000)⟩, ⟨127, false, (272757/500000)⟩, ⟨37, false, (109407/200000)⟩, ⟨478, true, (58313/500000)⟩, ⟨579, true, (117007/1000000)⟩, ⟨468, true, (39751/250000)⟩, ⟨679, true, (9543/62500)⟩, ⟨678, true, (29721/200000)⟩, ⟨567, true, (23139/200000)⟩, ⟨467, true, (7231/62500)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 43, 44, 54, 55, 56, 59, 62, 63, 65, 66, 68, 69, 72, 74, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 119, [88, 28, 21], ⟨45, true, (395181/1000000)⟩⟩, ⟨.polynomial 44, [89, 15, 74], ⟨14, true, (74081/200000)⟩⟩, ⟨.polynomial 120, [90, 6, 22], ⟨49, true, (417943/1000000)⟩⟩, ⟨.polynomial 45, [31, 19, 25], ⟨58, true, (50299/100000)⟩⟩, ⟨.polynomial 46, [22, 88, 82], ⟨235, true, (90083/250000)⟩⟩, ⟨.polynomial 102, [29, 88, 82], ⟨123, true, (284607/1000000)⟩⟩, ⟨.polynomial 79, [36, 17, 26], ⟨249, true, (502631/1000000)⟩⟩, ⟨.polynomial 116, [19, 90, 34], ⟨125, true, (9453/20000)⟩⟩]
def state60 : List Endpoint := [⟨125, true, (9453/20000)⟩, ⟨249, true, (502631/1000000)⟩, ⟨123, true, (284607/1000000)⟩, ⟨235, true, (90083/250000)⟩, ⟨58, true, (50299/100000)⟩, ⟨49, true, (417943/1000000)⟩, ⟨14, true, (74081/200000)⟩, ⟨45, true, (395181/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 121, [92, 13, 30], ⟨258, true, (416761/1000000)⟩⟩, ⟨.polynomial 49, [92, 91, 32], ⟨129, true, (195417/500000)⟩⟩, ⟨.polynomial 105, [58, 30, 55], ⟨469, true, (189861/500000)⟩⟩, ⟨.polynomial 106, [58, 33, 57], ⟨568, true, (373611/1000000)⟩⟩, ⟨.polynomial 107, [13, 53], ⟨378, true, (89767/500000)⟩⟩, ⟨.polynomial 108, [3, 53], ⟨179, true, (91211/500000)⟩⟩, ⟨.polynomial 53, [50, 69], ⟨589, true, (129031/1000000)⟩⟩, ⟨.polynomial 82, [50, 68], ⟨489, true, (63827/500000)⟩⟩]
def state61 : List Endpoint := [⟨489, true, (63827/500000)⟩, ⟨589, true, (129031/1000000)⟩, ⟨179, true, (91211/500000)⟩, ⟨378, true, (89767/500000)⟩, ⟨568, true, (373611/1000000)⟩, ⟨469, true, (189861/500000)⟩, ⟨129, true, (195417/500000)⟩, ⟨258, true, (416761/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 109, [26], ⟨134, false, (100483/125000)⟩⟩, ⟨.polynomial 110, [32], ⟨135, false, (817167/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 37, 104, 108, 16, 55, 53], ⟨146, true, (997/2500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 38, 105, 109, 107, 49, 61], ⟨467, true, (29113/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 102, 33, 110, 58, 15, 56], ⟨356, true, (197933/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [90, 103, 34, 111, 60, 39, 97], ⟨367, true, (165747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [91, 104, 35, 112, 50, 106, 65], ⟨567, true, (29101/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [90, 2, 57, 112, 90], ⟨36, false, (58273/250000)⟩⟩]
def state62 : List Endpoint := [⟨36, false, (58273/250000)⟩, ⟨567, true, (29101/250000)⟩, ⟨367, true, (165747/1000000)⟩, ⟨356, true, (197933/500000)⟩, ⟨467, true, (29113/250000)⟩, ⟨146, true, (997/2500)⟩, ⟨135, false, (817167/1000000)⟩, ⟨134, false, (100483/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [91, 3, 58, 113, 92, 23], ⟨46, false, (142821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [92, 4, 59, 114, 92], ⟨56, false, (353011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [93, 5, 60, 115, 29, 41], ⟨346, true, (244759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [94, 6, 61, 116, 28, 59], ⟨368, true, (20051/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [94, 0, 114, 117, 66, 24], ⟨56, true, (53659/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [95, 1, 115, 118, 96, 61], ⟨356, false, (259701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [96, 2, 116, 119, 59, 66, 15], ⟨569, true, (15999/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [95, 52, 59, 119, 117, 75, 19], ⟨678, true, (9429/62500)⟩⟩]
def state63 : List Endpoint := [⟨678, true, (9429/62500)⟩, ⟨569, true, (15999/100000)⟩, ⟨356, false, (259701/500000)⟩, ⟨56, true, (53659/250000)⟩, ⟨368, true, (20051/100000)⟩, ⟨346, true, (244759/1000000)⟩, ⟨56, false, (353011/1000000)⟩, ⟨46, false, (142821/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [94, 53, 116, 62, 114, 21, 1], ⟨679, true, (155141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [94, 14, 116, 66, 94], ⟨246, false, (348069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [95, 15, 117, 67, 95], ⟨126, false, (230039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [96, 16, 118, 68, 27, 45], ⟨156, true, (246149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [97, 17, 119, 69, 26, 62], ⟨169, true, (205399/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [94, 0, 119, 120, 74, 30], ⟨246, true, (212773/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [95, 1, 120, 121, 99, 64], ⟨146, false, (129897/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [96, 2, 121, 122, 70, 74, 23], ⟨468, true, (160407/1000000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (160407/1000000)⟩, ⟨146, false, (129897/250000)⟩, ⟨246, true, (212773/1000000)⟩, ⟨169, true, (205399/1000000)⟩, ⟨156, true, (246149/1000000)⟩, ⟨126, false, (230039/1000000)⟩, ⟨246, false, (348069/1000000)⟩, ⟨679, true, (155141/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨468, true, (160407/1000000)⟩, ⟨146, false, (129897/250000)⟩, ⟨246, true, (212773/1000000)⟩, ⟨169, true, (205399/1000000)⟩, ⟨156, true, (246149/1000000)⟩, ⟨126, false, (230039/1000000)⟩, ⟨246, false, (348069/1000000)⟩, ⟨679, true, (155141/1000000)⟩, ⟨678, true, (9429/62500)⟩, ⟨356, false, (259701/500000)⟩, ⟨56, true, (53659/250000)⟩, ⟨368, true, (20051/100000)⟩, ⟨346, true, (244759/1000000)⟩, ⟨56, false, (353011/1000000)⟩, ⟨46, false, (142821/500000)⟩, ⟨36, false, (58273/250000)⟩, ⟨567, true, (29101/250000)⟩, ⟨367, true, (165747/1000000)⟩, ⟨356, true, (197933/500000)⟩, ⟨467, true, (29113/250000)⟩, ⟨146, true, (997/2500)⟩, ⟨135, false, (817167/1000000)⟩, ⟨134, false, (100483/125000)⟩, ⟨179, true, (91211/500000)⟩, ⟨378, true, (89767/500000)⟩, ⟨129, true, (195417/500000)⟩, ⟨258, true, (416761/1000000)⟩, ⟨123, true, (284607/1000000)⟩, ⟨235, true, (90083/250000)⟩, ⟨49, true, (417943/1000000)⟩, ⟨14, true, (74081/200000)⟩, ⟨39, true, (118757/250000)⟩, ⟨38, true, (385877/1000000)⟩, ⟨13, true, (17919/62500)⟩, ⟨157, true, (185613/1000000)⟩, ⟨347, true, (87651/500000)⟩, ⟨137, true, (108467/500000)⟩, ⟨167, true, (4237/25000)⟩, ⟨145, true, (24517/125000)⟩, ⟨279, true, (191047/1000000)⟩, ⟨256, true, (68387/500000)⟩, ⟨17, true, (36881/200000)⟩, ⟨345, true, (182833/1000000)⟩, ⟨78, true, (192861/1000000)⟩, ⟨46, true, (141447/1000000)⟩, ⟨479, true, (55669/500000)⟩, ⟨578, true, (109311/1000000)⟩, ⟨236, true, (98607/1000000)⟩, ⟨16, true, (3147/31250)⟩, ⟨59, true, (65499/500000)⟩, ⟨248, true, (26899/200000)⟩, ⟨148, true, (151313/500000)⟩, ⟨359, true, (303007/1000000)⟩, ⟨124, true, (73217/100000)⟩, ⟨35, true, (91571/125000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 30, 31, 34, 35, 37, 38, 40, 41, 42, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 60, 62, 64, 65, 69, 71, 75, 76, 77, 78, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [22, 79, 36, 35, 52, 80, 78], ⟨579, true, (23459/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [63, 46, 83, 36, 48, 3, 89], ⟨267, true, (13769/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 36, 38, 86, 88, 83, 53], ⟨478, true, (116857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 19, 20, 87, 76, 18], ⟨37, false, (544199/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 20, 21, 88, 58, 14], ⟨57, true, (202607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 21, 22, 89, 37, 74, 97], ⟨78, false, (187139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [15, 22, 23, 90, 15], ⟨367, false, (154999/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 44, 26, 86, 60, 9], ⟨247, true, (10109/50000)⟩⟩]
def state65 : List Endpoint := [⟨247, true, (10109/50000)⟩, ⟨367, false, (154999/500000)⟩, ⟨78, false, (187139/500000)⟩, ⟨57, true, (202607/1000000)⟩, ⟨37, false, (544199/1000000)⟩, ⟨478, true, (116857/1000000)⟩, ⟨267, true, (13769/125000)⟩, ⟨579, true, (23459/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 45, 27, 87, 75, 13], ⟨127, false, (542483/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 46, 28, 88, 75, 34, 97], ⟨279, false, (10963/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [11, 47, 29, 89, 11], ⟨167, false, (38767/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [71, 88, 57, 45, 65, 44, 43], ⟨37, true, (5831/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [72, 89, 58, 46, 22, 60, 104], ⟨67, true, (22111/200000)⟩⟩, ⟨.polynomial 57, [0, 29], ⟨35, true, (733809/1000000)⟩⟩, ⟨.polynomial 58, [12, 33], ⟨124, true, (366727/500000)⟩⟩, ⟨.polynomial 83, [111, 59, 17], ⟨24, true, (22361/50000)⟩⟩]
def state66 : List Endpoint := [⟨24, true, (22361/50000)⟩, ⟨124, true, (366727/500000)⟩, ⟨35, true, (733809/1000000)⟩, ⟨67, true, (22111/200000)⟩, ⟨37, true, (5831/15625)⟩, ⟨167, false, (38767/125000)⟩, ⟨279, false, (10963/31250)⟩, ⟨127, false, (542483/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 59, [112, 26, 56], ⟨25, true, (44441/100000)⟩⟩, ⟨.polynomial 60, [113, 4, 15], ⟨27, true, (313707/1000000)⟩⟩, ⟨.polynomial 61, [113, 62, 30], ⟨34, true, (239603/500000)⟩⟩, ⟨.polynomial 0, [114, 111, 30], ⟨38, true, (38651/100000)⟩⟩, ⟨.polynomial 85, [15, 63, 66], ⟨58, true, (504779/1000000)⟩⟩, ⟨.polynomial 86, [13, 60, 66], ⟨249, true, (100913/200000)⟩⟩, ⟨.polynomial 65, [62, 111, 26], ⟨125, true, (475923/1000000)⟩⟩, ⟨.polynomial 87, [112, 21, 60], ⟨127, true, (46579/125000)⟩⟩]
def state67 : List Endpoint := [⟨127, true, (46579/125000)⟩, ⟨125, true, (475923/1000000)⟩, ⟨249, true, (100913/200000)⟩, ⟨58, true, (504779/1000000)⟩, ⟨38, true, (38651/100000)⟩, ⟨34, true, (239603/500000)⟩, ⟨27, true, (313707/1000000)⟩, ⟨25, true, (44441/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 2, [113, 112, 27], ⟨129, true, (391399/1000000)⟩⟩, ⟨.polynomial 67, [109, 107, 24], ⟨359, true, (60659/200000)⟩⟩, ⟨.polynomial 68, [105, 23, 103], ⟨148, true, (302857/1000000)⟩⟩, ⟨.polynomial 69, [46, 72, 34], ⟨469, true, (382931/1000000)⟩⟩, ⟨.polynomial 70, [44, 74, 36], ⟨568, true, (376579/1000000)⟩⟩, ⟨.polynomial 3, [15, 122, 62, 78, 100], ⟨15, true, (132487/1000000)⟩⟩, ⟨.polynomial 4, [16, 122, 125, 9, 102], ⟨56, true, (215163/1000000)⟩⟩, ⟨.polynomial 5, [58, 81, 122, 16, 95], ⟨234, true, (137207/1000000)⟩⟩]
def state68 : List Endpoint := [⟨234, true, (137207/1000000)⟩, ⟨56, true, (215163/1000000)⟩, ⟨15, true, (132487/1000000)⟩, ⟨568, true, (376579/1000000)⟩, ⟨469, true, (382931/1000000)⟩, ⟨148, true, (302857/1000000)⟩, ⟨359, true, (60659/200000)⟩, ⟨129, true, (391399/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 7, [17, 120, 10, 121, 95], ⟨246, true, (213327/1000000)⟩⟩, ⟨.polynomial 9, [19, 119, 13, 75, 107], ⟨358, true, (44221/250000)⟩⟩, ⟨.polynomial 13, [2, 7, 19, 120, 56], ⟨248, true, (136547/1000000)⟩⟩, ⟨.polynomial 71, [20, 54, 2, 114, 36], ⟨247, true, (202567/1000000)⟩⟩, ⟨.polynomial 15, [22, 114, 6, 10, 57], ⟨59, true, (66343/500000)⟩⟩, ⟨.polynomial 72, [23, 53, 6, 121, 46], ⟨57, true, (10149/50000)⟩⟩, ⟨.polynomial 111, [15, 58, 127, 76, 105], ⟨156, true, (247703/1000000)⟩⟩, ⟨.polynomial 19, [24, 117, 14, 77, 104], ⟨149, true, (46037/250000)⟩⟩]
def state69 : List Endpoint := [⟨149, true, (46037/250000)⟩, ⟨156, true, (247703/1000000)⟩, ⟨57, true, (10149/50000)⟩, ⟨59, true, (66343/500000)⟩, ⟨247, true, (202567/1000000)⟩, ⟨248, true, (136547/1000000)⟩, ⟨358, true, (44221/250000)⟩, ⟨246, true, (213327/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨149, true, (46037/250000)⟩, ⟨156, true, (247703/1000000)⟩, ⟨57, true, (10149/50000)⟩, ⟨59, true, (66343/500000)⟩, ⟨247, true, (202567/1000000)⟩, ⟨248, true, (136547/1000000)⟩, ⟨358, true, (44221/250000)⟩, ⟨246, true, (213327/1000000)⟩, ⟨234, true, (137207/1000000)⟩, ⟨56, true, (215163/1000000)⟩, ⟨15, true, (132487/1000000)⟩, ⟨568, true, (376579/1000000)⟩, ⟨469, true, (382931/1000000)⟩, ⟨148, true, (302857/1000000)⟩, ⟨359, true, (60659/200000)⟩, ⟨129, true, (391399/1000000)⟩, ⟨127, true, (46579/125000)⟩, ⟨125, true, (475923/1000000)⟩, ⟨38, true, (38651/100000)⟩, ⟨34, true, (239603/500000)⟩, ⟨27, true, (313707/1000000)⟩, ⟨25, true, (44441/100000)⟩, ⟨24, true, (22361/50000)⟩, ⟨124, true, (366727/500000)⟩, ⟨35, true, (733809/1000000)⟩, ⟨37, true, (5831/15625)⟩, ⟨167, false, (38767/125000)⟩, ⟨279, false, (10963/31250)⟩, ⟨127, false, (542483/1000000)⟩, ⟨367, false, (154999/500000)⟩, ⟨78, false, (187139/500000)⟩, ⟨37, false, (544199/1000000)⟩, ⟨478, true, (116857/1000000)⟩, ⟨579, true, (23459/200000)⟩, ⟨468, true, (160407/1000000)⟩, ⟨246, false, (348069/1000000)⟩, ⟨679, true, (155141/1000000)⟩, ⟨678, true, (9429/62500)⟩, ⟨56, false, (353011/1000000)⟩, ⟨46, false, (142821/500000)⟩, ⟨567, true, (29101/250000)⟩, ⟨356, true, (197933/500000)⟩, ⟨467, true, (29113/250000)⟩, ⟨146, true, (997/2500)⟩, ⟨135, false, (817167/1000000)⟩, ⟨134, false, (100483/125000)⟩, ⟨179, true, (91211/500000)⟩, ⟨378, true, (89767/500000)⟩, ⟨258, true, (416761/1000000)⟩, ⟨123, true, (284607/1000000)⟩, ⟨235, true, (90083/250000)⟩, ⟨49, true, (417943/1000000)⟩, ⟨14, true, (74081/200000)⟩, ⟨39, true, (118757/250000)⟩, ⟨13, true, (17919/62500)⟩, ⟨157, true, (185613/1000000)⟩, ⟨347, true, (87651/500000)⟩, ⟨256, true, (68387/500000)⟩, ⟨17, true, (36881/200000)⟩, ⟨46, true, (141447/1000000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 37, 39, 40, 46, 47, 48, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 73, 74, 75, 80, 81, 84, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 92, [100, 43, 59, 88, 61], ⟨16, true, (101231/1000000)⟩⟩, ⟨.polynomial 73, [101, 12, 98, 42, 39], ⟨368, true, (101749/500000)⟩⟩, ⟨.polynomial 93, [59, 90, 96, 43, 62], ⟨236, true, (99081/1000000)⟩⟩, ⟨.polynomial 74, [97, 15, 96, 46, 38], ⟨169, true, (208869/1000000)⟩⟩, ⟨.polynomial 74, [39, 66, 97, 47, 16], ⟨126, false, (112329/500000)⟩⟩, ⟨.polynomial 112, [94, 42, 52, 45, 34], ⟨578, true, (56337/500000)⟩⟩, ⟨.polynomial 113, [90, 46, 48, 61, 32], ⟨457, true, (104601/1000000)⟩⟩, ⟨.polynomial 94, [91, 43, 49, 53, 33], ⟨479, true, (57509/500000)⟩⟩]
def state70 : List Endpoint := [⟨479, true, (57509/500000)⟩, ⟨457, true, (104601/1000000)⟩, ⟨578, true, (56337/500000)⟩, ⟨126, false, (112329/500000)⟩, ⟨169, true, (208869/1000000)⟩, ⟨236, true, (99081/1000000)⟩, ⟨368, true, (101749/500000)⟩, ⟨16, true, (101231/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 76, [65, 26, 19, 111, 56, 108, 86], ⟨268, true, (150431/1000000)⟩⟩, ⟨.polynomial 23, [59, 108, 98, 31, 104, 28, 84], ⟨237, true, (175967/1000000)⟩⟩, ⟨.polynomial 24, [33, 107, 23, 111, 15, 9, 79], ⟨46, true, (35497/250000)⟩⟩, ⟨.polynomial 122, [103, 108, 24, 111, 102, 10, 50], ⟨138, true, (148789/500000)⟩⟩, ⟨.polynomial 95, [98, 37, 18, 111, 103, 14, 42], ⟨345, true, (46779/250000)⟩⟩, ⟨.polynomial 123, [26, 38, 1, 112, 104, 71, 58], ⟨78, true, (98179/500000)⟩⟩, ⟨.polynomial 28, [66, 109, 98, 35, 113, 31, 87], ⟨17, true, (186113/1000000)⟩⟩, ⟨.polynomial 29, [4, 30, 27, 117, 66, 109, 87], ⟨69, true, (154851/1000000)⟩⟩]
def state71 : List Endpoint := [⟨69, true, (154851/1000000)⟩, ⟨17, true, (186113/1000000)⟩, ⟨78, true, (98179/500000)⟩, ⟨345, true, (46779/250000)⟩, ⟨138, true, (148789/500000)⟩, ⟨46, true, (35497/250000)⟩, ⟨237, true, (175967/1000000)⟩, ⟨268, true, (150431/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 30, [40, 109, 30, 117, 19, 13, 92], ⟨256, true, (3431/25000)⟩⟩, ⟨.polynomial 31, [31, 37, 20, 7, 70, 112, 95], ⟨279, true, (7729/40000)⟩⟩, ⟨.polynomial 96, [101, 22, 18, 113, 103, 34, 45], ⟨145, true, (2013/10000)⟩⟩, ⟨.polynomial 97, [62, 1, 61, 34, 103, 112, 90], ⟨167, true, (34441/200000)⟩⟩, ⟨.polynomial 114, [43, 18, 33, 17, 25, 108, 89], ⟨346, true, (30917/125000)⟩⟩, ⟨.polynomial 99, [44, 108, 21, 11, 36, 77, 92], ⟨137, true, (221973/1000000)⟩⟩, ⟨.polynomial 33, [46, 54, 28, 121, 40, 15, 96], ⟨347, true, (17831/100000)⟩⟩, ⟨.polynomial 34, [46, 56, 23, 118, 38, 16, 94], ⟨157, true, (189009/1000000)⟩⟩]
def state72 : List Endpoint := [⟨157, true, (189009/1000000)⟩, ⟨347, true, (17831/100000)⟩, ⟨137, true, (221973/1000000)⟩, ⟨346, true, (30917/125000)⟩, ⟨167, true, (34441/200000)⟩, ⟨145, true, (2013/10000)⟩, ⟨279, true, (7729/40000)⟩, ⟨256, true, (3431/25000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 117, [32, 106, 47, 71, 73, 56, 69], ⟨278, true, (44211/200000)⟩⟩, ⟨.polynomial 118, [49, 71, 35, 112, 79, 58, 69], ⟨79, true, (55011/250000)⟩⟩, ⟨.polynomial 115, [126, 15, 5], ⟨34, true, (120581/250000)⟩⟩, ⟨.polynomial 101, [127, 26, 115], ⟨13, true, (287231/1000000)⟩⟩, ⟨.polynomial 42, [128, 125, 26], ⟨38, true, (194749/500000)⟩⟩, ⟨.polynomial 119, [128, 31, 22], ⟨45, true, (400581/1000000)⟩⟩, ⟨.polynomial 44, [129, 15, 114], ⟨14, true, (372113/1000000)⟩⟩, ⟨.polynomial 120, [130, 5, 23], ⟨49, true, (214031/500000)⟩⟩]
def state73 : List Endpoint := [⟨49, true, (214031/500000)⟩, ⟨14, true, (372113/1000000)⟩, ⟨45, true, (400581/1000000)⟩, ⟨38, true, (194749/500000)⟩, ⟨13, true, (287231/1000000)⟩, ⟨34, true, (120581/250000)⟩, ⟨79, true, (55011/250000)⟩, ⟨278, true, (44211/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨49, true, (214031/500000)⟩, ⟨14, true, (372113/1000000)⟩, ⟨45, true, (400581/1000000)⟩, ⟨38, true, (194749/500000)⟩, ⟨13, true, (287231/1000000)⟩, ⟨34, true, (120581/250000)⟩, ⟨278, true, (44211/200000)⟩, ⟨157, true, (189009/1000000)⟩, ⟨347, true, (17831/100000)⟩, ⟨137, true, (221973/1000000)⟩, ⟨167, true, (34441/200000)⟩, ⟨145, true, (2013/10000)⟩, ⟨279, true, (7729/40000)⟩, ⟨256, true, (3431/25000)⟩, ⟨69, true, (154851/1000000)⟩, ⟨17, true, (186113/1000000)⟩, ⟨78, true, (98179/500000)⟩, ⟨345, true, (46779/250000)⟩, ⟨46, true, (35497/250000)⟩, ⟨237, true, (175967/1000000)⟩, ⟨268, true, (150431/1000000)⟩, ⟨479, true, (57509/500000)⟩, ⟨457, true, (104601/1000000)⟩, ⟨578, true, (56337/500000)⟩, ⟨126, false, (112329/500000)⟩, ⟨169, true, (208869/1000000)⟩, ⟨236, true, (99081/1000000)⟩, ⟨368, true, (101749/500000)⟩, ⟨16, true, (101231/1000000)⟩, ⟨149, true, (46037/250000)⟩, ⟨156, true, (247703/1000000)⟩, ⟨57, true, (10149/50000)⟩, ⟨59, true, (66343/500000)⟩, ⟨247, true, (202567/1000000)⟩, ⟨248, true, (136547/1000000)⟩, ⟨358, true, (44221/250000)⟩, ⟨246, true, (213327/1000000)⟩, ⟨56, true, (215163/1000000)⟩, ⟨148, true, (302857/1000000)⟩, ⟨359, true, (60659/200000)⟩, ⟨124, true, (366727/500000)⟩, ⟨35, true, (733809/1000000)⟩, ⟨37, true, (5831/15625)⟩, ⟨127, false, (542483/1000000)⟩, ⟨37, false, (544199/1000000)⟩, ⟨478, true, (116857/1000000)⟩, ⟨579, true, (23459/200000)⟩, ⟨468, true, (160407/1000000)⟩, ⟨679, true, (155141/1000000)⟩, ⟨678, true, (9429/62500)⟩, ⟨567, true, (29101/250000)⟩, ⟨467, true, (29113/250000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 45, 46, 55, 56, 57, 60, 63, 64, 65, 66, 68, 69, 72, 74, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 45, [31, 16, 23], ⟨58, true, (128003/250000)⟩⟩, ⟨.polynomial 46, [20, 88, 82], ⟨235, true, (361967/1000000)⟩⟩, ⟨.polynomial 102, [28, 88, 82], ⟨123, true, (285081/1000000)⟩⟩, ⟨.polynomial 47, [36, 90, 25], ⟨245, true, (50021/125000)⟩⟩, ⟨.polynomial 79, [37, 16, 25], ⟨249, true, (51081/100000)⟩⟩, ⟨.polynomial 116, [18, 91, 35], ⟨125, true, (477943/1000000)⟩⟩, ⟨.polynomial 121, [93, 12, 29], ⟨258, true, (426729/1000000)⟩⟩, ⟨.polynomial 49, [93, 92, 32], ⟨129, true, (394869/1000000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (394869/1000000)⟩, ⟨258, true, (426729/1000000)⟩, ⟨125, true, (477943/1000000)⟩, ⟨249, true, (51081/100000)⟩, ⟨245, true, (50021/125000)⟩, ⟨123, true, (285081/1000000)⟩, ⟨235, true, (361967/1000000)⟩, ⟨58, true, (128003/250000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 105, [59, 29, 56], ⟨469, true, (386611/1000000)⟩⟩, ⟨.polynomial 106, [59, 32, 58], ⟨568, true, (189971/500000)⟩⟩, ⟨.polynomial 107, [13, 54], ⟨378, true, (182299/1000000)⟩⟩, ⟨.polynomial 108, [3, 54], ⟨179, true, (7419/40000)⟩⟩, ⟨.polynomial 53, [51, 70], ⟨589, true, (64577/500000)⟩⟩, ⟨.polynomial 82, [51, 69], ⟨489, true, (127751/1000000)⟩⟩, ⟨.polynomial 109, [25], ⟨134, false, (7987/10000)⟩⟩, ⟨.polynomial 110, [32], ⟨135, false, (203221/250000)⟩⟩]
def state75 : List Endpoint := [⟨135, false, (203221/250000)⟩, ⟨134, false, (7987/10000)⟩, ⟨489, true, (127751/1000000)⟩, ⟨589, true, (64577/500000)⟩, ⟨179, true, (7419/40000)⟩, ⟨378, true, (182299/1000000)⟩, ⟨568, true, (189971/500000)⟩, ⟨469, true, (386611/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 36, 105, 109, 17, 56, 54], ⟨146, true, (200047/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 37, 106, 110, 108, 50, 62], ⟨467, true, (116909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [90, 103, 32, 111, 59, 16, 57], ⟨356, true, (198537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [91, 104, 33, 112, 61, 38, 98], ⟨367, true, (167271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [92, 105, 34, 113, 51, 107, 66], ⟨567, true, (116839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [91, 2, 58, 113, 91], ⟨36, false, (5741/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,4, false⟩, [92, 3, 59, 114, 93, 24], ⟨46, false, (283919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [93, 4, 60, 115, 93], ⟨56, false, (351803/1000000)⟩⟩]
def state76 : List Endpoint := [⟨56, false, (351803/1000000)⟩, ⟨46, false, (283919/1000000)⟩, ⟨36, false, (5741/25000)⟩, ⟨567, true, (116839/1000000)⟩, ⟨367, true, (167271/1000000)⟩, ⟨356, true, (198537/500000)⟩, ⟨467, true, (116909/1000000)⟩, ⟨146, true, (200047/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [94, 5, 61, 116, 29, 41], ⟨346, true, (248159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [94, 52, 114, 117, 66, 24], ⟨56, true, (216419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [95, 53, 115, 118, 96, 61], ⟨356, false, (259327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [96, 54, 116, 119, 59, 66, 14], ⟨569, true, (160747/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [95, 50, 59, 119, 117, 75, 18], ⟨678, true, (152359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [94, 51, 116, 62, 114, 20, 1], ⟨679, true, (156613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [94, 13, 116, 66, 94], ⟨246, false, (13871/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [95, 14, 117, 67, 27, 93], ⟨256, false, (70189/250000)⟩⟩]
def state77 : List Endpoint := [⟨256, false, (70189/250000)⟩, ⟨246, false, (13871/40000)⟩, ⟨679, true, (156613/1000000)⟩, ⟨678, true, (152359/1000000)⟩, ⟨569, true, (160747/1000000)⟩, ⟨356, false, (259327/500000)⟩, ⟨56, true, (216419/1000000)⟩, ⟨346, true, (248159/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [96, 15, 118, 68, 26, 43], ⟨156, true, (249971/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [93, 58, 118, 119, 73, 28], ⟨246, true, (214403/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [94, 59, 119, 120, 98, 63], ⟨146, false, (64837/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [95, 60, 120, 121, 69, 73, 21], ⟨468, true, (10083/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 112, 45, 44, 75, 113, 111], ⟨579, true, (58743/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [96, 58, 116, 45, 63, 3, 122], ⟨267, true, (55241/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [22, 45, 47, 119, 121, 116, 76], ⟨478, true, (117009/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 18, 19, 120, 109, 17], ⟨37, false, (108489/200000)⟩⟩]
def state78 : List Endpoint := [⟨37, false, (108489/200000)⟩, ⟨478, true, (117009/1000000)⟩, ⟨267, true, (55241/500000)⟩, ⟨579, true, (58743/500000)⟩, ⟨468, true, (10083/62500)⟩, ⟨146, false, (64837/125000)⟩, ⟨246, true, (214403/1000000)⟩, ⟨156, true, (249971/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨37, false, (108489/200000)⟩, ⟨478, true, (117009/1000000)⟩, ⟨267, true, (55241/500000)⟩, ⟨579, true, (58743/500000)⟩, ⟨468, true, (10083/62500)⟩, ⟨146, false, (64837/125000)⟩, ⟨246, true, (214403/1000000)⟩, ⟨156, true, (249971/1000000)⟩, ⟨256, false, (70189/250000)⟩, ⟨246, false, (13871/40000)⟩, ⟨679, true, (156613/1000000)⟩, ⟨678, true, (152359/1000000)⟩, ⟨356, false, (259327/500000)⟩, ⟨56, true, (216419/1000000)⟩, ⟨346, true, (248159/1000000)⟩, ⟨56, false, (351803/1000000)⟩, ⟨46, false, (283919/1000000)⟩, ⟨567, true, (116839/1000000)⟩, ⟨367, true, (167271/1000000)⟩, ⟨356, true, (198537/500000)⟩, ⟨467, true, (116909/1000000)⟩, ⟨146, true, (200047/500000)⟩, ⟨135, false, (203221/250000)⟩, ⟨134, false, (7987/10000)⟩, ⟨179, true, (7419/40000)⟩, ⟨378, true, (182299/1000000)⟩, ⟨129, true, (394869/1000000)⟩, ⟨258, true, (426729/1000000)⟩, ⟨123, true, (285081/1000000)⟩, ⟨235, true, (361967/1000000)⟩, ⟨49, true, (214031/500000)⟩, ⟨14, true, (372113/1000000)⟩, ⟨38, true, (194749/500000)⟩, ⟨13, true, (287231/1000000)⟩, ⟨157, true, (189009/1000000)⟩, ⟨347, true, (17831/100000)⟩, ⟨167, true, (34441/200000)⟩, ⟨145, true, (2013/10000)⟩, ⟨279, true, (7729/40000)⟩, ⟨256, true, (3431/25000)⟩, ⟨17, true, (186113/1000000)⟩, ⟨78, true, (98179/500000)⟩, ⟨345, true, (46779/250000)⟩, ⟨46, true, (35497/250000)⟩, ⟨479, true, (57509/500000)⟩, ⟨578, true, (56337/500000)⟩, ⟨126, false, (112329/500000)⟩, ⟨16, true, (101231/1000000)⟩, ⟨59, true, (66343/500000)⟩, ⟨248, true, (136547/1000000)⟩, ⟨124, true, (366727/500000)⟩, ⟨35, true, (733809/1000000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 37, 38, 40, 41, 43, 44, 47, 48, 50, 51, 52, 53, 55, 56, 57, 58, 61, 63, 64, 68, 72, 74, 80, 81, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 17, 18, 81, 51, 13], ⟨57, true, (204113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 18, 19, 82, 33, 67, 90], ⟨78, false, (185927/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [14, 19, 20, 83, 14], ⟨367, false, (61763/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 39, 23, 79, 53, 9], ⟨247, true, (101877/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 40, 24, 80, 68, 50], ⟨127, false, (540267/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 41, 25, 81, 68, 31, 90], ⟨279, false, (348183/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [11, 42, 26, 82, 11], ⟨167, false, (308787/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 81, 52, 41, 58, 40, 39], ⟨37, true, (187569/500000)⟩⟩]
def state79 : List Endpoint := [⟨37, true, (187569/500000)⟩, ⟨167, false, (308787/1000000)⟩, ⟨279, false, (348183/1000000)⟩, ⟨127, false, (540267/1000000)⟩, ⟨247, true, (101877/500000)⟩, ⟨367, false, (61763/200000)⟩, ⟨78, false, (185927/500000)⟩, ⟨57, true, (204113/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 82, 53, 42, 21, 55, 97], ⟨67, true, (55459/500000)⟩⟩, ⟨.polynomial 57, [0, 26], ⟨35, true, (734607/1000000)⟩⟩, ⟨.polynomial 58, [12, 30], ⟨124, true, (734241/1000000)⟩⟩, ⟨.polynomial 83, [104, 54, 17], ⟨24, true, (449391/1000000)⟩⟩, ⟨.polynomial 59, [105, 25, 51], ⟨25, true, (446659/1000000)⟩⟩, ⟨.polynomial 61, [105, 56, 27], ⟨34, true, (483147/1000000)⟩⟩, ⟨.polynomial 85, [13, 55, 59], ⟨58, true, (102629/200000)⟩⟩, ⟨.polynomial 86, [11, 53, 59], ⟨249, true, (511997/1000000)⟩⟩]
def state80 : List Endpoint := [⟨249, true, (511997/1000000)⟩, ⟨58, true, (102629/200000)⟩, ⟨34, true, (483147/1000000)⟩, ⟨25, true, (446659/1000000)⟩, ⟨24, true, (449391/1000000)⟩, ⟨124, true, (734241/1000000)⟩, ⟨35, true, (734607/1000000)⟩, ⟨67, true, (55459/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 65, [55, 102, 23], ⟨125, true, (480211/1000000)⟩⟩, ⟨.polynomial 87, [103, 19, 53], ⟨127, true, (375687/1000000)⟩⟩, ⟨.polynomial 67, [99, 97, 21], ⟨359, true, (151743/500000)⟩⟩, ⟨.polynomial 68, [95, 20, 93], ⟨148, true, (303009/1000000)⟩⟩, ⟨.polynomial 69, [40, 64, 30], ⟨469, true, (19427/50000)⟩⟩, ⟨.polynomial 70, [38, 66, 32], ⟨568, true, (23867/62500)⟩⟩, ⟨.polynomial 3, [12, 112, 55, 70, 90], ⟨15, true, (133273/1000000)⟩⟩, ⟨.polynomial 4, [13, 112, 115, 8, 92], ⟨56, true, (43351/200000)⟩⟩]
def state81 : List Endpoint := [⟨56, true, (43351/200000)⟩, ⟨15, true, (133273/1000000)⟩, ⟨568, true, (23867/62500)⟩, ⟨469, true, (19427/50000)⟩, ⟨148, true, (303009/1000000)⟩, ⟨359, true, (151743/500000)⟩, ⟨127, true, (375687/1000000)⟩, ⟨125, true, (480211/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 5, [52, 73, 112, 13, 85], ⟨234, true, (138137/1000000)⟩⟩, ⟨.polynomial 7, [14, 110, 9, 111, 85], ⟨246, true, (26843/125000)⟩⟩, ⟨.polynomial 9, [16, 109, 58, 68, 97], ⟨358, true, (89899/500000)⟩⟩, ⟨.polynomial 13, [2, 7, 16, 110, 50], ⟨248, true, (1379/10000)⟩⟩, ⟨.polynomial 71, [17, 48, 2, 104, 33], ⟨247, true, (203993/1000000)⟩⟩, ⟨.polynomial 15, [19, 104, 6, 10, 51], ⟨59, true, (133801/1000000)⟩⟩, ⟨.polynomial 72, [20, 47, 6, 111, 42], ⟨57, true, (204353/1000000)⟩⟩, ⟨.polynomial 111, [14, 52, 117, 68, 95], ⟨156, true, (251051/1000000)⟩⟩]
def state82 : List Endpoint := [⟨156, true, (251051/1000000)⟩, ⟨57, true, (204353/1000000)⟩, ⟨59, true, (133801/1000000)⟩, ⟨247, true, (203993/1000000)⟩, ⟨248, true, (1379/10000)⟩, ⟨358, true, (89899/500000)⟩, ⟨246, true, (26843/125000)⟩, ⟨234, true, (138137/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 19, [21, 107, 58, 69, 94], ⟨149, true, (37539/200000)⟩⟩, ⟨.polynomial 92, [125, 54, 76, 113, 86], ⟨16, true, (50787/500000)⟩⟩, ⟨.polynomial 73, [126, 12, 123, 53, 49], ⟨368, true, (51479/250000)⟩⟩, ⟨.polynomial 73, [50, 90, 124, 54, 13], ⟨36, false, (45029/200000)⟩⟩, ⟨.polynomial 93, [75, 116, 122, 55, 88], ⟨236, true, (99393/1000000)⟩⟩, ⟨.polynomial 74, [123, 16, 122, 58, 46], ⟨169, true, (423/2000)⟩⟩, ⟨.polynomial 74, [47, 92, 123, 59, 17], ⟨126, false, (219927/1000000)⟩⟩, ⟨.polynomial 112, [120, 50, 64, 56, 36], ⟨578, true, (22971/200000)⟩⟩]
def state83 : List Endpoint := [⟨578, true, (22971/200000)⟩, ⟨126, false, (219927/1000000)⟩, ⟨169, true, (423/2000)⟩, ⟨236, true, (99393/1000000)⟩, ⟨36, false, (45029/200000)⟩, ⟨368, true, (51479/250000)⟩, ⟨16, true, (50787/500000)⟩, ⟨149, true, (37539/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 113, [116, 57, 60, 74, 33], ⟨457, true, (106749/1000000)⟩⟩, ⟨.polynomial 94, [117, 51, 61, 65, 34], ⟨479, true, (11739/100000)⟩⟩, ⟨.polynomial 76, [81, 74, 20, 137, 69, 134, 112], ⟨268, true, (76409/500000)⟩⟩, ⟨.polynomial 23, [72, 134, 124, 31, 130, 29, 110], ⟨237, true, (88513/500000)⟩⟩, ⟨.polynomial 24, [33, 133, 24, 137, 16, 10, 105], ⟨46, true, (71169/500000)⟩⟩, ⟨.polynomial 122, [129, 134, 25, 137, 128, 11, 61], ⟨138, true, (149773/500000)⟩⟩, ⟨.polynomial 95, [124, 38, 19, 137, 129, 15, 44], ⟨345, true, (23737/125000)⟩⟩, ⟨.polynomial 123, [27, 39, 1, 138, 130, 87, 70], ⟨78, true, (49717/250000)⟩⟩]
def state84 : List Endpoint := [⟨78, true, (49717/250000)⟩, ⟨345, true, (23737/125000)⟩, ⟨138, true, (149773/500000)⟩, ⟨46, true, (71169/500000)⟩, ⟨237, true, (88513/500000)⟩, ⟨268, true, (76409/500000)⟩, ⟨479, true, (11739/100000)⟩, ⟨457, true, (106749/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨78, true, (49717/250000)⟩, ⟨345, true, (23737/125000)⟩, ⟨46, true, (71169/500000)⟩, ⟨237, true, (88513/500000)⟩, ⟨268, true, (76409/500000)⟩, ⟨479, true, (11739/100000)⟩, ⟨457, true, (106749/1000000)⟩, ⟨578, true, (22971/200000)⟩, ⟨126, false, (219927/1000000)⟩, ⟨169, true, (423/2000)⟩, ⟨236, true, (99393/1000000)⟩, ⟨36, false, (45029/200000)⟩, ⟨368, true, (51479/250000)⟩, ⟨16, true, (50787/500000)⟩, ⟨149, true, (37539/200000)⟩, ⟨156, true, (251051/1000000)⟩, ⟨57, true, (204353/1000000)⟩, ⟨59, true, (133801/1000000)⟩, ⟨247, true, (203993/1000000)⟩, ⟨248, true, (1379/10000)⟩, ⟨358, true, (89899/500000)⟩, ⟨246, true, (26843/125000)⟩, ⟨234, true, (138137/1000000)⟩, ⟨56, true, (43351/200000)⟩, ⟨15, true, (133273/1000000)⟩, ⟨469, true, (19427/50000)⟩, ⟨148, true, (303009/1000000)⟩, ⟨359, true, (151743/500000)⟩, ⟨127, true, (375687/1000000)⟩, ⟨125, true, (480211/1000000)⟩, ⟨25, true, (446659/1000000)⟩, ⟨124, true, (734241/1000000)⟩, ⟨35, true, (734607/1000000)⟩, ⟨37, true, (187569/500000)⟩, ⟨279, false, (348183/1000000)⟩, ⟨127, false, (540267/1000000)⟩, ⟨37, false, (108489/200000)⟩, ⟨478, true, (117009/1000000)⟩, ⟨579, true, (58743/500000)⟩, ⟨468, true, (10083/62500)⟩, ⟨256, false, (70189/250000)⟩, ⟨679, true, (156613/1000000)⟩, ⟨678, true, (152359/1000000)⟩, ⟨567, true, (116839/1000000)⟩, ⟨467, true, (116909/1000000)⟩, ⟨146, true, (200047/500000)⟩, ⟨135, false, (203221/250000)⟩, ⟨134, false, (7987/10000)⟩, ⟨179, true, (7419/40000)⟩, ⟨378, true, (182299/1000000)⟩, ⟨129, true, (394869/1000000)⟩, ⟨123, true, (285081/1000000)⟩, ⟨49, true, (214031/500000)⟩, ⟨14, true, (372113/1000000)⟩, ⟨38, true, (194749/500000)⟩, ⟨13, true, (287231/1000000)⟩, ⟨347, true, (17831/100000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨189, false, (147869127447/250000000000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 35, 37, 38, 40, 42, 43, 48, 49, 51, 52, 56, 58, 59, 65, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 83, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 28, [53, 92, 81, 30, 96, 29, 70], ⟨17, true, (93651/500000)⟩⟩, ⟨.polynomial 29, [3, 51, 26, 100, 53, 92, 70], ⟨69, true, (4917/31250)⟩⟩, ⟨.polynomial 30, [34, 92, 29, 100, 19, 12, 75], ⟨256, true, (27509/200000)⟩⟩, ⟨.polynomial 77, [90, 93, 83, 13, 30, 94, 43], ⟨139, true, (303677/1000000)⟩⟩, ⟨.polynomial 124, [84, 7, 0, 96, 31, 32, 50], ⟨279, true, (24407/125000)⟩⟩, ⟨.polynomial 96, [85, 23, 19, 97, 87, 33, 39], ⟨145, true, (102483/500000)⟩⟩, ⟨.polynomial 97, [51, 1, 50, 56, 87, 96, 74], ⟨167, true, (87183/500000)⟩⟩, ⟨.polynomial 114, [38, 19, 33, 17, 26, 92, 73], ⟨346, true, (125067/500000)⟩⟩]
def state85 : List Endpoint := [⟨346, true, (125067/500000)⟩, ⟨167, true, (87183/500000)⟩, ⟨145, true, (102483/500000)⟩, ⟨279, true, (24407/125000)⟩, ⟨139, true, (303677/1000000)⟩, ⟨256, true, (27509/200000)⟩, ⟨69, true, (4917/31250)⟩, ⟨17, true, (93651/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 99, [39, 92, 22, 11, 58, 64, 76], ⟨137, true, (7047/31250)⟩⟩, ⟨.polynomial 33, [41, 46, 29, 105, 63, 15, 80], ⟨347, true, (180341/1000000)⟩⟩, ⟨.polynomial 34, [41, 48, 24, 102, 60, 16, 78], ⟨157, true, (38267/200000)⟩⟩, ⟨.polynomial 117, [33, 90, 42, 60, 62, 48, 58], ⟨278, true, (45087/200000)⟩⟩, ⟨.polynomial 118, [44, 60, 36, 96, 67, 50, 58], ⟨79, true, (359/1600)⟩⟩, ⟨.polynomial 115, [110, 15, 5], ⟨34, true, (15171/31250)⟩⟩, ⟨.polynomial 101, [111, 27, 99], ⟨13, true, (143787/500000)⟩⟩, ⟨.polynomial 42, [112, 109, 27], ⟨38, true, (97979/250000)⟩⟩]
def state86 : List Endpoint := [⟨38, true, (97979/250000)⟩, ⟨13, true, (143787/500000)⟩, ⟨34, true, (15171/31250)⟩, ⟨79, true, (359/1600)⟩, ⟨278, true, (45087/200000)⟩, ⟨157, true, (38267/200000)⟩, ⟨347, true, (180341/1000000)⟩, ⟨137, true, (7047/31250)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 44, [112, 15, 97], ⟨14, true, (186651/500000)⟩⟩, ⟨.polynomial 120, [113, 4, 22], ⟨49, true, (86953/200000)⟩⟩, ⟨.polynomial 45, [34, 18, 25], ⟨58, true, (129519/250000)⟩⟩, ⟨.polynomial 46, [22, 111, 105], ⟨235, true, (181513/500000)⟩⟩, ⟨.polynomial 102, [30, 111, 105], ⟨123, true, (285393/1000000)⟩⟩, ⟨.polynomial 47, [39, 113, 27], ⟨245, true, (201871/500000)⟩⟩, ⟨.polynomial 79, [40, 17, 27], ⟨249, true, (516639/1000000)⟩⟩, ⟨.polynomial 116, [20, 114, 38], ⟨125, true, (120399/250000)⟩⟩]
def state87 : List Endpoint := [⟨125, true, (120399/250000)⟩, ⟨249, true, (516639/1000000)⟩, ⟨245, true, (201871/500000)⟩, ⟨123, true, (285393/1000000)⟩, ⟨235, true, (181513/500000)⟩, ⟨58, true, (129519/250000)⟩, ⟨49, true, (86953/200000)⟩, ⟨14, true, (186651/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 121, [116, 12, 31], ⟨258, true, (43329/100000)⟩⟩, ⟨.polynomial 49, [116, 115, 34], ⟨129, true, (159/400)⟩⟩, ⟨.polynomial 105, [70, 31, 67], ⟨469, true, (6108/15625)⟩⟩, ⟨.polynomial 106, [70, 34, 69], ⟨568, true, (384053/1000000)⟩⟩, ⟨.polynomial 107, [12, 64], ⟨378, true, (92051/500000)⟩⟩, ⟨.polynomial 108, [3, 64], ⟨179, true, (46893/250000)⟩⟩, ⟨.polynomial 53, [57, 93], ⟨589, true, (25847/200000)⟩⟩, ⟨.polynomial 82, [57, 92], ⟨489, true, (25563/200000)⟩⟩]
def state88 : List Endpoint := [⟨489, true, (25563/200000)⟩, ⟨589, true, (25847/200000)⟩, ⟨179, true, (46893/250000)⟩, ⟨378, true, (92051/500000)⟩, ⟨568, true, (384053/1000000)⟩, ⟨469, true, (6108/15625)⟩, ⟨129, true, (159/400)⟩, ⟨258, true, (43329/100000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨489, true, (25563/200000)⟩, ⟨589, true, (25847/200000)⟩, ⟨179, true, (46893/250000)⟩, ⟨378, true, (92051/500000)⟩, ⟨568, true, (384053/1000000)⟩, ⟨469, true, (6108/15625)⟩, ⟨129, true, (159/400)⟩, ⟨258, true, (43329/100000)⟩, ⟨125, true, (120399/250000)⟩, ⟨249, true, (516639/1000000)⟩, ⟨245, true, (201871/500000)⟩, ⟨123, true, (285393/1000000)⟩, ⟨235, true, (181513/500000)⟩, ⟨58, true, (129519/250000)⟩, ⟨49, true, (86953/200000)⟩, ⟨14, true, (186651/500000)⟩, ⟨38, true, (97979/250000)⟩, ⟨13, true, (143787/500000)⟩, ⟨34, true, (15171/31250)⟩, ⟨157, true, (38267/200000)⟩, ⟨347, true, (180341/1000000)⟩, ⟨137, true, (7047/31250)⟩, ⟨167, true, (87183/500000)⟩, ⟨145, true, (102483/500000)⟩, ⟨279, true, (24407/125000)⟩, ⟨256, true, (27509/200000)⟩, ⟨69, true, (4917/31250)⟩, ⟨17, true, (93651/500000)⟩, ⟨78, true, (49717/250000)⟩, ⟨345, true, (23737/125000)⟩, ⟨46, true, (71169/500000)⟩, ⟨237, true, (88513/500000)⟩, ⟨268, true, (76409/500000)⟩, ⟨479, true, (11739/100000)⟩, ⟨457, true, (106749/1000000)⟩, ⟨578, true, (22971/200000)⟩, ⟨126, false, (219927/1000000)⟩, ⟨169, true, (423/2000)⟩, ⟨236, true, (99393/1000000)⟩, ⟨36, false, (45029/200000)⟩, ⟨368, true, (51479/250000)⟩, ⟨16, true, (50787/500000)⟩, ⟨149, true, (37539/200000)⟩, ⟨57, true, (204353/1000000)⟩, ⟨59, true, (133801/1000000)⟩, ⟨247, true, (203993/1000000)⟩, ⟨248, true, (1379/10000)⟩, ⟨358, true, (89899/500000)⟩, ⟨246, true, (26843/125000)⟩, ⟨56, true, (43351/200000)⟩, ⟨148, true, (303009/1000000)⟩, ⟨359, true, (151743/500000)⟩, ⟨124, true, (734241/1000000)⟩, ⟨35, true, (734607/1000000)⟩, ⟨37, true, (187569/500000)⟩, ⟨478, true, (117009/1000000)⟩, ⟨579, true, (58743/500000)⟩, ⟨468, true, (10083/62500)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 55, 58, 59, 63, 64, 65, 69, 70, 71, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 109, [23], ⟨134, false, (397517/500000)⟩⟩, ⟨.polynomial 110, [30], ⟨135, false, (101263/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 34, 96, 100, 17, 54, 52], ⟨146, true, (400983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 35, 97, 101, 99, 48, 58], ⟨467, true, (14649/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 94, 30, 102, 57, 16, 55], ⟨356, true, (397913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 95, 31, 103, 59, 36, 89], ⟨367, true, (168331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 96, 32, 104, 49, 98, 62], ⟨567, true, (117117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [82, 2, 56, 104, 82], ⟨56, false, (87741/250000)⟩⟩]
def state89 : List Endpoint := [⟨56, false, (87741/250000)⟩, ⟨567, true, (117117/1000000)⟩, ⟨367, true, (168331/1000000)⟩, ⟨356, true, (397913/1000000)⟩, ⟨467, true, (14649/125000)⟩, ⟨146, true, (400983/1000000)⟩, ⟨135, false, (101263/125000)⟩, ⟨134, false, (397517/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [83, 3, 57, 105, 26, 37], ⟨346, true, (50087/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [83, 49, 103, 106, 62, 22], ⟨56, true, (217611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [84, 50, 104, 107, 85, 57], ⟨356, false, (129537/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [85, 51, 105, 108, 55, 62, 12], ⟨569, true, (161261/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [84, 46, 55, 108, 106, 69, 16], ⟨678, true, (76667/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [83, 47, 105, 58, 103, 18, 1], ⟨679, true, (78773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [83, 11, 105, 62, 83], ⟨246, false, (172943/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [84, 12, 106, 63, 25, 82], ⟨256, false, (279527/1000000)⟩⟩]
def state90 : List Endpoint := [⟨256, false, (279527/1000000)⟩, ⟨246, false, (172943/500000)⟩, ⟨679, true, (78773/500000)⟩, ⟨678, true, (76667/500000)⟩, ⟨569, true, (161261/1000000)⟩, ⟨356, false, (129537/250000)⟩, ⟨56, true, (217611/1000000)⟩, ⟨346, true, (50087/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [85, 13, 107, 64, 24, 39], ⟨156, true, (252627/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [82, 54, 107, 108, 69, 26], ⟨246, true, (26943/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [83, 55, 108, 109, 87, 60], ⟨146, false, (103617/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [84, 56, 109, 110, 65, 69, 19], ⟨468, true, (32391/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 101, 41, 40, 71, 102, 100], ⟨579, true, (117621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [85, 54, 105, 41, 59, 3, 111], ⟨267, true, (13839/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 41, 43, 108, 110, 105, 72], ⟨478, true, (117109/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 16, 17, 109, 98, 62], ⟨37, false, (270447/500000)⟩⟩]
def state91 : List Endpoint := [⟨37, false, (270447/500000)⟩, ⟨478, true, (117109/1000000)⟩, ⟨267, true, (13839/125000)⟩, ⟨579, true, (117621/1000000)⟩, ⟨468, true, (32391/200000)⟩, ⟨146, false, (103617/200000)⟩, ⟨246, true, (26943/125000)⟩, ⟨156, true, (252627/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 17, 18, 110, 77, 14], ⟨57, true, (205101/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [14, 18, 19, 111, 41, 96, 119], ⟨78, false, (92563/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [15, 19, 20, 112, 15], ⟨367, false, (308031/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 49, 23, 108, 79, 9], ⟨247, true, (102389/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [9, 50, 24, 109, 97, 64], ⟨127, false, (107721/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [10, 51, 25, 110, 97, 35, 119], ⟨279, false, (346467/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [11, 52, 26, 111, 11], ⟨167, false, (307893/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [93, 110, 66, 50, 84, 48, 47], ⟨37, true, (376459/1000000)⟩⟩]
def state92 : List Endpoint := [⟨37, true, (376459/1000000)⟩, ⟨167, false, (307893/1000000)⟩, ⟨279, false, (346467/1000000)⟩, ⟨127, false, (107721/200000)⟩, ⟨247, true, (102389/500000)⟩, ⟨367, false, (308031/1000000)⟩, ⟨78, false, (92563/250000)⟩, ⟨57, true, (205101/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨37, true, (376459/1000000)⟩, ⟨167, false, (307893/1000000)⟩, ⟨279, false, (346467/1000000)⟩, ⟨127, false, (107721/200000)⟩, ⟨247, true, (102389/500000)⟩, ⟨367, false, (308031/1000000)⟩, ⟨78, false, (92563/250000)⟩, ⟨57, true, (205101/1000000)⟩, ⟨37, false, (270447/500000)⟩, ⟨478, true, (117109/1000000)⟩, ⟨267, true, (13839/125000)⟩, ⟨579, true, (117621/1000000)⟩, ⟨468, true, (32391/200000)⟩, ⟨146, false, (103617/200000)⟩, ⟨246, true, (26943/125000)⟩, ⟨156, true, (252627/1000000)⟩, ⟨256, false, (279527/1000000)⟩, ⟨246, false, (172943/500000)⟩, ⟨679, true, (78773/500000)⟩, ⟨678, true, (76667/500000)⟩, ⟨356, false, (129537/250000)⟩, ⟨56, true, (217611/1000000)⟩, ⟨346, true, (50087/200000)⟩, ⟨56, false, (87741/250000)⟩, ⟨567, true, (117117/1000000)⟩, ⟨356, true, (397913/1000000)⟩, ⟨467, true, (14649/125000)⟩, ⟨146, true, (400983/1000000)⟩, ⟨135, false, (101263/125000)⟩, ⟨134, false, (397517/500000)⟩, ⟨179, true, (46893/250000)⟩, ⟨378, true, (92051/500000)⟩, ⟨129, true, (159/400)⟩, ⟨258, true, (43329/100000)⟩, ⟨123, true, (285393/1000000)⟩, ⟨235, true, (181513/500000)⟩, ⟨49, true, (86953/200000)⟩, ⟨14, true, (186651/500000)⟩, ⟨38, true, (97979/250000)⟩, ⟨13, true, (143787/500000)⟩, ⟨157, true, (38267/200000)⟩, ⟨347, true, (180341/1000000)⟩, ⟨167, true, (87183/500000)⟩, ⟨145, true, (102483/500000)⟩, ⟨279, true, (24407/125000)⟩, ⟨256, true, (27509/200000)⟩, ⟨17, true, (93651/500000)⟩, ⟨78, true, (49717/250000)⟩, ⟨345, true, (23737/125000)⟩, ⟨46, true, (71169/500000)⟩, ⟨479, true, (11739/100000)⟩, ⟨578, true, (22971/200000)⟩, ⟨16, true, (50787/500000)⟩, ⟨59, true, (133801/1000000)⟩, ⟨248, true, (1379/10000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨169, false, (353713/1000000)⟩, ⟨368, false, (69871/200000)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 34, 35, 38, 39, 43, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 65, 67, 73, 76, 78, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 76, 51, 40, 21, 52, 91], ⟨67, true, (111161/1000000)⟩⟩, ⟨.polynomial 57, [0, 25], ⟨35, true, (91891/125000)⟩⟩, ⟨.polynomial 58, [12, 28], ⟨124, true, (367377/500000)⟩⟩, ⟨.polynomial 83, [98, 52, 17], ⟨24, true, (225441/500000)⟩⟩, ⟨.polynomial 59, [99, 25, 49], ⟨25, true, (112039/250000)⟩⟩, ⟨.polynomial 61, [99, 54, 27], ⟨34, true, (485773/1000000)⟩⟩, ⟨.polynomial 85, [13, 53, 57], ⟨58, true, (64853/125000)⟩⟩, ⟨.polynomial 86, [11, 51, 57], ⟨249, true, (32339/62500)⟩⟩]
def state93 : List Endpoint := [⟨249, true, (32339/62500)⟩, ⟨58, true, (64853/125000)⟩, ⟨34, true, (485773/1000000)⟩, ⟨25, true, (112039/250000)⟩, ⟨24, true, (225441/500000)⟩, ⟨124, true, (367377/500000)⟩, ⟨35, true, (91891/125000)⟩, ⟨67, true, (111161/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 65, [53, 96, 23], ⟨125, true, (120793/250000)⟩⟩, ⟨.polynomial 87, [97, 19, 51], ⟨127, true, (189039/500000)⟩⟩, ⟨.polynomial 67, [93, 91, 21], ⟨359, true, (303621/1000000)⟩⟩, ⟨.polynomial 68, [89, 20, 87], ⟨148, true, (303109/1000000)⟩⟩, ⟨.polynomial 69, [38, 62, 30], ⟨469, true, (6127/15625)⟩⟩, ⟨.polynomial 70, [37, 64, 32], ⟨568, true, (192653/500000)⟩⟩, ⟨.polynomial 3, [12, 106, 53, 67, 84], ⟨15, true, (133793/1000000)⟩⟩, ⟨.polynomial 4, [13, 106, 109, 8, 86], ⟨56, true, (27229/125000)⟩⟩]
def state94 : List Endpoint := [⟨56, true, (27229/125000)⟩, ⟨15, true, (133793/1000000)⟩, ⟨568, true, (192653/500000)⟩, ⟨469, true, (6127/15625)⟩, ⟨148, true, (303109/1000000)⟩, ⟨359, true, (303621/1000000)⟩, ⟨127, true, (189039/500000)⟩, ⟨125, true, (120793/250000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 5, [50, 70, 106, 13, 79], ⟨234, true, (138751/1000000)⟩⟩, ⟨.polynomial 7, [14, 104, 9, 105, 79], ⟨246, true, (215767/1000000)⟩⟩, ⟨.polynomial 9, [16, 103, 56, 66, 91], ⟨358, true, (181823/1000000)⟩⟩, ⟨.polynomial 10, [58, 0, 57, 103, 91], ⟨138, true, (37667/125000)⟩⟩, ⟨.polynomial 13, [3, 8, 17, 105, 49], ⟨248, true, (138847/1000000)⟩⟩, ⟨.polynomial 71, [18, 47, 3, 99, 34], ⟨247, true, (102467/500000)⟩⟩, ⟨.polynomial 15, [20, 99, 7, 11, 50], ⟨59, true, (134537/1000000)⟩⟩, ⟨.polynomial 72, [21, 47, 7, 106, 43], ⟨57, true, (102629/500000)⟩⟩]
def state95 : List Endpoint := [⟨57, true, (102629/500000)⟩, ⟨59, true, (134537/1000000)⟩, ⟨247, true, (102467/500000)⟩, ⟨248, true, (138847/1000000)⟩, ⟨138, true, (37667/125000)⟩, ⟨358, true, (181823/1000000)⟩, ⟨246, true, (215767/1000000)⟩, ⟨234, true, (138751/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 111, [15, 51, 112, 67, 90], ⟨156, true, (253379/1000000)⟩⟩, ⟨.polynomial 19, [22, 102, 57, 68, 89], ⟨149, true, (190279/1000000)⟩⟩, ⟨.polynomial 92, [120, 53, 75, 108, 82], ⟨16, true, (101807/1000000)⟩⟩, ⟨.polynomial 73, [121, 13, 118, 52, 50], ⟨368, true, (10377/50000)⟩⟩, ⟨.polynomial 73, [51, 86, 119, 53, 14], ⟨36, false, (8887/40000)⟩⟩, ⟨.polynomial 93, [74, 111, 117, 54, 84], ⟨236, true, (19921/200000)⟩⟩, ⟨.polynomial 74, [118, 17, 117, 57, 47], ⟨169, true, (213247/1000000)⟩⟩, ⟨.polynomial 74, [48, 88, 118, 58, 18], ⟨126, false, (108451/500000)⟩⟩]
def state96 : List Endpoint := [⟨126, false, (108451/500000)⟩, ⟨169, true, (213247/1000000)⟩, ⟨236, true, (19921/200000)⟩, ⟨36, false, (8887/40000)⟩, ⟨368, true, (10377/50000)⟩, ⟨16, true, (101807/1000000)⟩, ⟨149, true, (190279/1000000)⟩, ⟨156, true, (253379/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 112, [115, 51, 63, 56, 37], ⟨578, true, (116291/1000000)⟩⟩, ⟨.polynomial 113, [111, 57, 59, 73, 34], ⟨457, true, (54101/500000)⟩⟩, ⟨.polynomial 94, [112, 52, 60, 64, 35], ⟨479, true, (118981/1000000)⟩⟩, ⟨.polynomial 76, [80, 73, 21, 132, 68, 129, 107], ⟨268, true, (154459/1000000)⟩⟩, ⟨.polynomial 23, [71, 129, 119, 32, 125, 30, 105], ⟨237, true, (88867/500000)⟩⟩, ⟨.polynomial 24, [34, 128, 25, 132, 16, 10, 100], ⟨46, true, (142577/1000000)⟩⟩, ⟨.polynomial 95, [118, 38, 19, 131, 123, 14, 44], ⟨345, true, (95893/500000)⟩⟩, ⟨.polynomial 123, [27, 39, 19, 132, 124, 85, 68], ⟨78, true, (40137/200000)⟩⟩]
def state97 : List Endpoint := [⟨78, true, (40137/200000)⟩, ⟨345, true, (95893/500000)⟩, ⟨46, true, (142577/1000000)⟩, ⟨237, true, (88867/500000)⟩, ⟨268, true, (154459/1000000)⟩, ⟨479, true, (118981/1000000)⟩, ⟨457, true, (54101/500000)⟩, ⟨578, true, (116291/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨78, true, (40137/200000)⟩, ⟨345, true, (95893/500000)⟩, ⟨46, true, (142577/1000000)⟩, ⟨237, true, (88867/500000)⟩, ⟨268, true, (154459/1000000)⟩, ⟨479, true, (118981/1000000)⟩, ⟨457, true, (54101/500000)⟩, ⟨578, true, (116291/1000000)⟩, ⟨126, false, (108451/500000)⟩, ⟨169, true, (213247/1000000)⟩, ⟨236, true, (19921/200000)⟩, ⟨36, false, (8887/40000)⟩, ⟨368, true, (10377/50000)⟩, ⟨16, true, (101807/1000000)⟩, ⟨149, true, (190279/1000000)⟩, ⟨156, true, (253379/1000000)⟩, ⟨57, true, (102629/500000)⟩, ⟨59, true, (134537/1000000)⟩, ⟨247, true, (102467/500000)⟩, ⟨248, true, (138847/1000000)⟩, ⟨358, true, (181823/1000000)⟩, ⟨246, true, (215767/1000000)⟩, ⟨234, true, (138751/1000000)⟩, ⟨56, true, (27229/125000)⟩, ⟨15, true, (133793/1000000)⟩, ⟨469, true, (6127/15625)⟩, ⟨148, true, (303109/1000000)⟩, ⟨359, true, (303621/1000000)⟩, ⟨127, true, (189039/500000)⟩, ⟨125, true, (120793/250000)⟩, ⟨25, true, (112039/250000)⟩, ⟨124, true, (367377/500000)⟩, ⟨35, true, (91891/125000)⟩, ⟨37, true, (376459/1000000)⟩, ⟨279, false, (346467/1000000)⟩, ⟨127, false, (107721/200000)⟩, ⟨37, false, (270447/500000)⟩, ⟨478, true, (117109/1000000)⟩, ⟨267, true, (13839/125000)⟩, ⟨579, true, (117621/1000000)⟩, ⟨468, true, (32391/200000)⟩, ⟨256, false, (279527/1000000)⟩, ⟨679, true, (78773/500000)⟩, ⟨678, true, (76667/500000)⟩, ⟨567, true, (117117/1000000)⟩, ⟨467, true, (14649/125000)⟩, ⟨146, true, (400983/1000000)⟩, ⟨135, false, (101263/125000)⟩, ⟨134, false, (397517/500000)⟩, ⟨179, true, (46893/250000)⟩, ⟨378, true, (92051/500000)⟩, ⟨129, true, (159/400)⟩, ⟨123, true, (285393/1000000)⟩, ⟨49, true, (86953/200000)⟩, ⟨14, true, (186651/500000)⟩, ⟨38, true, (97979/250000)⟩, ⟨13, true, (143787/500000)⟩, ⟨347, true, (180341/1000000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (256943921673/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 35, 37, 38, 40, 42, 43, 48, 49, 50, 51, 52, 56, 58, 59, 64, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 81, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 28, [54, 90, 79, 30, 94, 29, 68], ⟨17, true, (47029/250000)⟩⟩, ⟨.polynomial 29, [3, 52, 26, 98, 54, 90, 68], ⟨69, true, (159043/1000000)⟩⟩, ⟨.polynomial 30, [34, 90, 29, 98, 19, 12, 73], ⟨256, true, (137749/1000000)⟩⟩, ⟨.polynomial 77, [88, 91, 81, 13, 30, 92, 44], ⟨139, true, (38141/125000)⟩⟩, ⟨.polynomial 124, [82, 7, 0, 94, 31, 32, 51], ⟨279, true, (197133/1000000)⟩⟩, ⟨.polynomial 96, [83, 23, 19, 95, 85, 33, 39], ⟨145, true, (207569/1000000)⟩⟩, ⟨.polynomial 97, [52, 1, 51, 57, 85, 94, 72], ⟨167, true, (44033/250000)⟩⟩, ⟨.polynomial 114, [38, 19, 33, 17, 26, 90, 71], ⟨346, true, (15751/62500)⟩⟩]
def state98 : List Endpoint := [⟨346, true, (15751/62500)⟩, ⟨167, true, (44033/250000)⟩, ⟨145, true, (207569/1000000)⟩, ⟨279, true, (197133/1000000)⟩, ⟨139, true, (38141/125000)⟩, ⟨256, true, (137749/1000000)⟩, ⟨69, true, (159043/1000000)⟩, ⟨17, true, (47029/250000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 99, [39, 90, 22, 11, 59, 65, 74], ⟨137, true, (114009/500000)⟩⟩, ⟨.polynomial 33, [41, 46, 29, 103, 64, 15, 78], ⟨347, true, (181779/1000000)⟩⟩, ⟨.polynomial 34, [41, 49, 24, 100, 61, 16, 76], ⟨157, true, (38597/200000)⟩⟩, ⟨.polynomial 117, [33, 88, 42, 61, 63, 48, 59], ⟨278, true, (57103/250000)⟩⟩, ⟨.polynomial 118, [44, 61, 36, 94, 68, 51, 59], ⟨79, true, (9093/40000)⟩⟩, ⟨.polynomial 115, [108, 15, 5], ⟨34, true, (487593/1000000)⟩⟩, ⟨.polynomial 101, [109, 27, 97], ⟨13, true, (287807/1000000)⟩⟩, ⟨.polynomial 42, [110, 107, 27], ⟨38, true, (19677/50000)⟩⟩]
def state99 : List Endpoint := [⟨38, true, (19677/50000)⟩, ⟨13, true, (287807/1000000)⟩, ⟨34, true, (487593/1000000)⟩, ⟨79, true, (9093/40000)⟩, ⟨278, true, (57103/250000)⟩, ⟨157, true, (38597/200000)⟩, ⟨347, true, (181779/1000000)⟩, ⟨137, true, (114009/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 44, [110, 15, 95], ⟨14, true, (93529/250000)⟩⟩, ⟨.polynomial 120, [111, 4, 22], ⟨49, true, (219653/500000)⟩⟩, ⟨.polynomial 45, [34, 18, 25], ⟨58, true, (261117/500000)⟩⟩, ⟨.polynomial 46, [22, 109, 103], ⟨235, true, (181867/500000)⟩⟩, ⟨.polynomial 102, [30, 109, 103], ⟨123, true, (57121/200000)⟩⟩, ⟨.polynomial 79, [39, 16, 26], ⟨249, true, (65131/125000)⟩⟩, ⟨.polynomial 116, [19, 111, 37], ⟨125, true, (15129/31250)⟩⟩, ⟨.polynomial 121, [113, 11, 30], ⟨258, true, (437703/1000000)⟩⟩]
def state100 : List Endpoint := [⟨258, true, (437703/1000000)⟩, ⟨125, true, (15129/31250)⟩, ⟨249, true, (65131/125000)⟩, ⟨123, true, (57121/200000)⟩, ⟨235, true, (181867/500000)⟩, ⟨58, true, (261117/500000)⟩, ⟨49, true, (219653/500000)⟩, ⟨14, true, (93529/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 49, [113, 112, 33], ⟨129, true, (399247/1000000)⟩⟩, ⟨.polynomial 125, [109, 16, 14], ⟨135, true, (514003/1000000)⟩⟩, ⟨.polynomial 105, [71, 31, 68], ⟨469, true, (393719/1000000)⟩⟩, ⟨.polynomial 106, [71, 34, 70], ⟨568, true, (193371/500000)⟩⟩, ⟨.polynomial 107, [12, 64], ⟨378, true, (92731/500000)⟩⟩, ⟨.polynomial 108, [4, 64], ⟨179, true, (37809/200000)⟩⟩, ⟨.polynomial 53, [57, 91], ⟨589, true, (129293/1000000)⟩⟩, ⟨.polynomial 109, [25], ⟨134, false, (792431/1000000)⟩⟩]
def state101 : List Endpoint := [⟨134, false, (792431/1000000)⟩, ⟨589, true, (129293/1000000)⟩, ⟨179, true, (37809/200000)⟩, ⟨378, true, (92731/500000)⟩, ⟨568, true, (193371/500000)⟩, ⟨469, true, (393719/1000000)⟩, ⟨135, true, (514003/1000000)⟩, ⟨129, true, (399247/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 110, [33], ⟨135, false, (404107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [109, 37, 125, 129, 16, 64, 59], ⟨146, true, (50199/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [110, 38, 126, 130, 128, 52, 71], ⟨467, true, (58689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [110, 123, 33, 131, 67, 15, 62], ⟨356, true, (398483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [111, 124, 34, 132, 69, 39, 118], ⟨367, true, (169053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [112, 125, 35, 133, 53, 127, 76], ⟨567, true, (117301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [111, 2, 61, 133, 111], ⟨56, false, (175197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [111, 51, 131, 134, 71, 20], ⟨56, true, (27303/125000)⟩⟩]
def state102 : List Endpoint := [⟨56, true, (27303/125000)⟩, ⟨56, false, (175197/500000)⟩, ⟨567, true, (117301/1000000)⟩, ⟨367, true, (169053/1000000)⟩, ⟨356, true, (398483/1000000)⟩, ⟨467, true, (58689/500000)⟩, ⟨146, true, (50199/125000)⟩, ⟨135, false, (404107/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨56, true, (27303/125000)⟩, ⟨56, false, (175197/500000)⟩, ⟨567, true, (117301/1000000)⟩, ⟨367, true, (169053/1000000)⟩, ⟨356, true, (398483/1000000)⟩, ⟨467, true, (58689/500000)⟩, ⟨146, true, (50199/125000)⟩, ⟨135, false, (404107/500000)⟩, ⟨134, false, (792431/1000000)⟩, ⟨589, true, (129293/1000000)⟩, ⟨179, true, (37809/200000)⟩, ⟨378, true, (92731/500000)⟩, ⟨568, true, (193371/500000)⟩, ⟨469, true, (393719/1000000)⟩, ⟨135, true, (514003/1000000)⟩, ⟨129, true, (399247/1000000)⟩, ⟨258, true, (437703/1000000)⟩, ⟨125, true, (15129/31250)⟩, ⟨249, true, (65131/125000)⟩, ⟨123, true, (57121/200000)⟩, ⟨235, true, (181867/500000)⟩, ⟨49, true, (219653/500000)⟩, ⟨14, true, (93529/250000)⟩, ⟨38, true, (19677/50000)⟩, ⟨13, true, (287807/1000000)⟩, ⟨34, true, (487593/1000000)⟩, ⟨157, true, (38597/200000)⟩, ⟨347, true, (181779/1000000)⟩, ⟨137, true, (114009/500000)⟩, ⟨167, true, (44033/250000)⟩, ⟨145, true, (207569/1000000)⟩, ⟨279, true, (197133/1000000)⟩, ⟨256, true, (137749/1000000)⟩, ⟨17, true, (47029/250000)⟩, ⟨78, true, (40137/200000)⟩, ⟨345, true, (95893/500000)⟩, ⟨46, true, (142577/1000000)⟩, ⟨479, true, (118981/1000000)⟩, ⟨457, true, (54101/500000)⟩, ⟨578, true, (116291/1000000)⟩, ⟨126, false, (108451/500000)⟩, ⟨169, true, (213247/1000000)⟩, ⟨236, true, (19921/200000)⟩, ⟨36, false, (8887/40000)⟩, ⟨368, true, (10377/50000)⟩, ⟨16, true, (101807/1000000)⟩, ⟨149, true, (190279/1000000)⟩, ⟨57, true, (102629/500000)⟩, ⟨59, true, (134537/1000000)⟩, ⟨247, true, (102467/500000)⟩, ⟨248, true, (138847/1000000)⟩, ⟨358, true, (181823/1000000)⟩, ⟨246, true, (215767/1000000)⟩, ⟨148, true, (303109/1000000)⟩, ⟨359, true, (303621/1000000)⟩, ⟨124, true, (367377/500000)⟩, ⟨35, true, (91891/125000)⟩, ⟨127, false, (107721/200000)⟩, ⟨478, true, (117109/1000000)⟩, ⟨267, true, (13839/125000)⟩, ⟨468, true, (32391/200000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 37, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 66, 67, 71, 72, 75, 77, 78, 80, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [75, 44, 94, 97, 76, 51], ⟨356, false, (129449/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [76, 45, 95, 98, 49, 55, 10], ⟨569, true, (161609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [75, 40, 49, 98, 96, 62, 14], ⟨678, true, (76991/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [74, 41, 95, 52, 93, 16, 1], ⟨679, true, (1977/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [74, 10, 95, 56, 74], ⟨246, false, (345277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [75, 11, 96, 57, 22, 35], ⟨156, true, (10179/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [63, 35, 65, 97, 56, 59, 64], ⟨468, true, (3249/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [73, 48, 97, 98, 62, 25], ⟨246, true, (27049/125000)⟩⟩]
def state103 : List Endpoint := [⟨246, true, (27049/125000)⟩, ⟨468, true, (3249/20000)⟩, ⟨156, true, (10179/40000)⟩, ⟨246, false, (345277/1000000)⟩, ⟨679, true, (1977/12500)⟩, ⟨678, true, (76991/500000)⟩, ⟨569, true, (161609/1000000)⟩, ⟨356, false, (129449/250000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [74, 49, 98, 99, 78, 54], ⟨146, false, (12941/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 91, 37, 36, 63, 92, 90], ⟨579, true, (58859/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [75, 47, 95, 37, 52, 2, 100], ⟨267, true, (55439/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 37, 39, 98, 99, 95, 64], ⟨478, true, (14647/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [11, 14, 15, 99, 88, 55], ⟨37, false, (33741/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 15, 16, 100, 69, 13], ⟨57, true, (41153/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 16, 17, 101, 37, 86, 108], ⟨78, false, (23073/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [14, 17, 18, 102, 14], ⟨367, false, (61499/200000)⟩⟩]
def state104 : List Endpoint := [⟨367, false, (61499/200000)⟩, ⟨78, false, (23073/62500)⟩, ⟨57, true, (41153/200000)⟩, ⟨37, false, (33741/62500)⟩, ⟨478, true, (14647/125000)⟩, ⟨267, true, (55439/500000)⟩, ⟨579, true, (58859/500000)⟩, ⟨146, false, (12941/25000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 45, 21, 98, 71, 8], ⟨247, true, (205487/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [8, 46, 22, 99, 87, 57], ⟨127, false, (537501/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 47, 23, 100, 87, 33, 108], ⟨279, false, (21581/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [10, 48, 24, 101, 10], ⟨167, false, (153631/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [83, 100, 59, 46, 76, 44, 43], ⟨37, true, (377367/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [84, 101, 60, 47, 21, 66, 115], ⟨67, true, (111327/1000000)⟩⟩, ⟨.polynomial 57, [0, 24], ⟨35, true, (367739/500000)⟩⟩, ⟨.polynomial 58, [12, 28], ⟨124, true, (367553/500000)⟩⟩]
def state105 : List Endpoint := [⟨124, true, (367553/500000)⟩, ⟨35, true, (367739/500000)⟩, ⟨67, true, (111327/1000000)⟩, ⟨37, true, (377367/1000000)⟩, ⟨167, false, (153631/500000)⟩, ⟨279, false, (21581/62500)⟩, ⟨127, false, (537501/1000000)⟩, ⟨247, true, (205487/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 83, [122, 60, 16], ⟨24, true, (451969/1000000)⟩⟩, ⟨.polynomial 59, [123, 25, 57], ⟨25, true, (449173/1000000)⟩⟩, ⟨.polynomial 85, [12, 60, 65], ⟨58, true, (522741/1000000)⟩⟩, ⟨.polynomial 86, [10, 58, 64], ⟨249, true, (521601/1000000)⟩⟩, ⟨.polynomial 65, [60, 119, 22], ⟨125, true, (60653/125000)⟩⟩, ⟨.polynomial 87, [120, 18, 58], ⟨127, true, (38001/100000)⟩⟩, ⟨.polynomial 67, [117, 115, 20], ⟨359, true, (151859/500000)⟩⟩, ⟨.polynomial 68, [113, 19, 111], ⟨148, true, (37897/125000)⟩⟩]
def state106 : List Endpoint := [⟨148, true, (37897/125000)⟩, ⟨359, true, (151859/500000)⟩, ⟨127, true, (38001/100000)⟩, ⟨125, true, (60653/125000)⟩, ⟨249, true, (521601/1000000)⟩, ⟨58, true, (522741/1000000)⟩, ⟨25, true, (449173/1000000)⟩, ⟨24, true, (451969/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨148, true, (37897/125000)⟩, ⟨359, true, (151859/500000)⟩, ⟨127, true, (38001/100000)⟩, ⟨125, true, (60653/125000)⟩, ⟨249, true, (521601/1000000)⟩, ⟨58, true, (522741/1000000)⟩, ⟨25, true, (449173/1000000)⟩, ⟨24, true, (451969/1000000)⟩, ⟨124, true, (367553/500000)⟩, ⟨35, true, (367739/500000)⟩, ⟨37, true, (377367/1000000)⟩, ⟨167, false, (153631/500000)⟩, ⟨279, false, (21581/62500)⟩, ⟨127, false, (537501/1000000)⟩, ⟨367, false, (61499/200000)⟩, ⟨78, false, (23073/62500)⟩, ⟨37, false, (33741/62500)⟩, ⟨478, true, (14647/125000)⟩, ⟨579, true, (58859/500000)⟩, ⟨146, false, (12941/25000)⟩, ⟨468, true, (3249/20000)⟩, ⟨246, false, (345277/1000000)⟩, ⟨679, true, (1977/12500)⟩, ⟨678, true, (76991/500000)⟩, ⟨356, false, (129449/250000)⟩, ⟨56, false, (175197/500000)⟩, ⟨567, true, (117301/1000000)⟩, ⟨356, true, (398483/1000000)⟩, ⟨467, true, (58689/500000)⟩, ⟨146, true, (50199/125000)⟩, ⟨135, false, (404107/500000)⟩, ⟨134, false, (792431/1000000)⟩, ⟨179, true, (37809/200000)⟩, ⟨378, true, (92731/500000)⟩, ⟨135, true, (514003/1000000)⟩, ⟨129, true, (399247/1000000)⟩, ⟨258, true, (437703/1000000)⟩, ⟨123, true, (57121/200000)⟩, ⟨235, true, (181867/500000)⟩, ⟨49, true, (219653/500000)⟩, ⟨14, true, (93529/250000)⟩, ⟨38, true, (19677/50000)⟩, ⟨13, true, (287807/1000000)⟩, ⟨34, true, (487593/1000000)⟩, ⟨157, true, (38597/200000)⟩, ⟨347, true, (181779/1000000)⟩, ⟨145, true, (207569/1000000)⟩, ⟨256, true, (137749/1000000)⟩, ⟨17, true, (47029/250000)⟩, ⟨345, true, (95893/500000)⟩, ⟨46, true, (142577/1000000)⟩, ⟨479, true, (118981/1000000)⟩, ⟨578, true, (116291/1000000)⟩, ⟨149, true, (190279/1000000)⟩, ⟨59, true, (134537/1000000)⟩, ⟨248, true, (138847/1000000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 25, 27, 28, 29, 31, 33, 34, 36, 37, 38, 39, 40, 42, 43, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 64, 65, 67, 68, 69, 71, 78, 80, 82, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 69, [28, 51, 22], ⟨469, true, (394519/1000000)⟩⟩, ⟨.polynomial 70, [27, 53, 24], ⟨568, true, (193787/500000)⟩⟩, ⟨.polynomial 3, [11, 92, 44, 56, 71], ⟨15, true, (67069/500000)⟩⟩, ⟨.polynomial 4, [12, 92, 95, 8, 73], ⟨56, true, (218573/1000000)⟩⟩, ⟨.polynomial 5, [41, 59, 92, 12, 66], ⟨234, true, (6959/50000)⟩⟩, ⟨.polynomial 7, [13, 90, 9, 91, 66], ⟨246, true, (54137/250000)⟩⟩, ⟨.polynomial 9, [15, 89, 47, 55, 78], ⟨358, true, (36641/200000)⟩⟩, ⟨.polynomial 10, [49, 0, 48, 41, 78], ⟨138, true, (37863/125000)⟩⟩]
def state107 : List Endpoint := [⟨138, true, (37863/125000)⟩, ⟨358, true, (36641/200000)⟩, ⟨246, true, (54137/250000)⟩, ⟨234, true, (6959/50000)⟩, ⟨56, true, (218573/1000000)⟩, ⟨15, true, (67069/500000)⟩, ⟨568, true, (193787/500000)⟩, ⟨469, true, (394519/1000000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 13, [3, 8, 16, 91, 39], ⟨248, true, (139521/1000000)⟩⟩, ⟨.polynomial 71, [17, 37, 3, 86, 28], ⟨247, true, (41119/200000)⟩⟩, ⟨.polynomial 15, [19, 86, 7, 11, 40], ⟨59, true, (135037/1000000)⟩⟩, ⟨.polynomial 72, [20, 37, 7, 93, 35], ⟨57, true, (205871/1000000)⟩⟩, ⟨.polynomial 126, [49, 65, 47, 96, 77], ⟨139, true, (307097/1000000)⟩⟩, ⟨.polynomial 19, [21, 89, 48, 59, 76], ⟨149, true, (6003/31250)⟩⟩, ⟨.polynomial 92, [106, 43, 64, 95, 71], ⟨16, true, (20393/200000)⟩⟩, ⟨.polynomial 73, [107, 13, 104, 42, 40], ⟨368, true, (208631/1000000)⟩⟩]
def state108 : List Endpoint := [⟨368, true, (208631/1000000)⟩, ⟨16, true, (20393/200000)⟩, ⟨149, true, (6003/31250)⟩, ⟨139, true, (307097/1000000)⟩, ⟨57, true, (205871/1000000)⟩, ⟨59, true, (135037/1000000)⟩, ⟨247, true, (41119/200000)⟩, ⟨248, true, (139521/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 93, [63, 97, 102, 43, 72], ⟨236, true, (99749/1000000)⟩⟩, ⟨.polynomial 74, [103, 16, 102, 46, 38], ⟨169, true, (214431/1000000)⟩⟩, ⟨.polynomial 112, [100, 41, 51, 44, 32], ⟨578, true, (117319/1000000)⟩⟩, ⟨.polynomial 113, [96, 45, 47, 63, 30], ⟨457, true, (54613/500000)⟩⟩, ⟨.polynomial 94, [97, 42, 48, 52, 31], ⟨479, true, (15011/125000)⟩⟩, ⟨.polynomial 76, [68, 62, 19, 116, 57, 113, 92], ⟨268, true, (155557/1000000)⟩⟩, ⟨.polynomial 23, [60, 113, 104, 29, 109, 65, 90], ⟨237, true, (178229/1000000)⟩⟩, ⟨.polynomial 24, [31, 112, 23, 116, 14, 8, 85], ⟨46, true, (17843/125000)⟩⟩]
def state109 : List Endpoint := [⟨46, true, (17843/125000)⟩, ⟨237, true, (178229/1000000)⟩, ⟨268, true, (155557/1000000)⟩, ⟨479, true, (15011/125000)⟩, ⟨457, true, (54613/500000)⟩, ⟨578, true, (117319/1000000)⟩, ⟨169, true, (214431/1000000)⟩, ⟨236, true, (99749/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 95, [103, 34, 17, 115, 107, 12, 39], ⟨345, true, (4827/25000)⟩⟩, ⟨.polynomial 123, [25, 35, 17, 116, 108, 73, 56], ⟨78, true, (202003/1000000)⟩⟩, ⟨.polynomial 28, [66, 113, 103, 32, 117, 29, 92], ⟨17, true, (47169/250000)⟩⟩, ⟨.polynomial 29, [3, 62, 26, 121, 66, 113, 92], ⟨69, true, (80093/500000)⟩⟩, ⟨.polynomial 30, [37, 113, 29, 121, 17, 11, 97], ⟨256, true, (4309/31250)⟩⟩, ⟨.polynomial 124, [105, 6, 16, 116, 30, 31, 59], ⟨279, true, (198649/1000000)⟩⟩, ⟨.polynomial 96, [106, 20, 16, 117, 108, 32, 42], ⟨145, true, (209461/1000000)⟩⟩, ⟨.polynomial 97, [60, 1, 59, 66, 108, 116, 95], ⟨167, true, (88727/500000)⟩⟩]
def state110 : List Endpoint := [⟨167, true, (88727/500000)⟩, ⟨145, true, (209461/1000000)⟩, ⟨279, true, (198649/1000000)⟩, ⟨256, true, (4309/31250)⟩, ⟨69, true, (80093/500000)⟩, ⟨17, true, (47169/250000)⟩, ⟨78, true, (202003/1000000)⟩, ⟨345, true, (4827/25000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨167, true, (88727/500000)⟩, ⟨145, true, (209461/1000000)⟩, ⟨279, true, (198649/1000000)⟩, ⟨256, true, (4309/31250)⟩, ⟨69, true, (80093/500000)⟩, ⟨17, true, (47169/250000)⟩, ⟨78, true, (202003/1000000)⟩, ⟨345, true, (4827/25000)⟩, ⟨46, true, (17843/125000)⟩, ⟨237, true, (178229/1000000)⟩, ⟨268, true, (155557/1000000)⟩, ⟨479, true, (15011/125000)⟩, ⟨457, true, (54613/500000)⟩, ⟨578, true, (117319/1000000)⟩, ⟨169, true, (214431/1000000)⟩, ⟨236, true, (99749/1000000)⟩, ⟨368, true, (208631/1000000)⟩, ⟨16, true, (20393/200000)⟩, ⟨149, true, (6003/31250)⟩, ⟨57, true, (205871/1000000)⟩, ⟨59, true, (135037/1000000)⟩, ⟨247, true, (41119/200000)⟩, ⟨248, true, (139521/1000000)⟩, ⟨358, true, (36641/200000)⟩, ⟨246, true, (54137/250000)⟩, ⟨234, true, (6959/50000)⟩, ⟨56, true, (218573/1000000)⟩, ⟨15, true, (67069/500000)⟩, ⟨148, true, (37897/125000)⟩, ⟨359, true, (151859/500000)⟩, ⟨124, true, (367553/500000)⟩, ⟨35, true, (367739/500000)⟩, ⟨37, true, (377367/1000000)⟩, ⟨127, false, (537501/1000000)⟩, ⟨37, false, (33741/62500)⟩, ⟨478, true, (14647/125000)⟩, ⟨579, true, (58859/500000)⟩, ⟨468, true, (3249/20000)⟩, ⟨679, true, (1977/12500)⟩, ⟨678, true, (76991/500000)⟩, ⟨567, true, (117301/1000000)⟩, ⟨467, true, (58689/500000)⟩, ⟨135, false, (404107/500000)⟩, ⟨134, false, (792431/1000000)⟩, ⟨179, true, (37809/200000)⟩, ⟨378, true, (92731/500000)⟩, ⟨129, true, (399247/1000000)⟩, ⟨123, true, (57121/200000)⟩, ⟨38, true, (19677/50000)⟩, ⟨13, true, (287807/1000000)⟩, ⟨347, true, (181779/1000000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 33, 40, 41, 42, 45, 48, 49, 50, 52, 54, 55, 58, 60, 62, 63, 64, 65, 67, 69, 73, 74, 77, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.polynomial 114, [30, 16, 28, 15, 22, 76, 57], ⟨346, true, (253289/1000000)⟩⟩, ⟨.polynomial 99, [31, 76, 19, 10, 47, 51, 60], ⟨137, true, (9191/40000)⟩⟩, ⟨.polynomial 33, [33, 37, 25, 88, 50, 14, 64], ⟨347, true, (22847/125000)⟩⟩, ⟨.polynomial 34, [33, 39, 21, 85, 49, 15, 62], ⟨157, true, (194139/1000000)⟩⟩, ⟨.polynomial 117, [29, 74, 34, 49, 51, 39, 47], ⟨278, true, (230611/1000000)⟩⟩, ⟨.polynomial 118, [36, 49, 32, 80, 54, 41, 47], ⟨79, true, (114693/500000)⟩⟩, ⟨.polynomial 40, [94, 10, 86], ⟨29, true, (173093/500000)⟩⟩, ⟨.polynomial 115, [94, 15, 6], ⟨34, true, (489033/1000000)⟩⟩]
def state111 : List Endpoint := [⟨34, true, (489033/1000000)⟩, ⟨29, true, (173093/500000)⟩, ⟨79, true, (114693/500000)⟩, ⟨278, true, (230611/1000000)⟩, ⟨157, true, (194139/1000000)⟩, ⟨347, true, (22847/125000)⟩, ⟨137, true, (9191/40000)⟩, ⟨346, true, (253289/1000000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 101, [95, 25, 84], ⟨13, true, (57593/200000)⟩⟩, ⟨.polynomial 42, [96, 93, 25], ⟨38, true, (394631/1000000)⟩⟩, ⟨.polynomial 44, [96, 15, 82], ⟨14, true, (93669/250000)⟩⟩, ⟨.polynomial 120, [97, 5, 22], ⟨49, true, (221237/500000)⟩⟩, ⟨.polynomial 45, [31, 18, 25], ⟨58, true, (525193/1000000)⟩⟩, ⟨.polynomial 46, [22, 95, 90], ⟨235, true, (364229/1000000)⟩⟩, ⟨.polynomial 102, [29, 95, 90], ⟨123, true, (285749/1000000)⟩⟩, ⟨.polynomial 79, [36, 17, 26], ⟨249, true, (131083/250000)⟩⟩]
def state112 : List Endpoint := [⟨249, true, (131083/250000)⟩, ⟨123, true, (285749/1000000)⟩, ⟨235, true, (364229/1000000)⟩, ⟨58, true, (525193/1000000)⟩, ⟨49, true, (221237/500000)⟩, ⟨14, true, (93669/250000)⟩, ⟨38, true, (394631/1000000)⟩, ⟨13, true, (57593/200000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 121, [98, 11, 29], ⟨258, true, (44093/100000)⟩⟩, ⟨.polynomial 49, [98, 97, 31], ⟨129, true, (400431/1000000)⟩⟩, ⟨.polynomial 125, [95, 16, 14], ⟨135, true, (258457/500000)⟩⟩, ⟨.polynomial 105, [60, 30, 57], ⟨469, true, (197813/500000)⟩⟩, ⟨.polynomial 106, [60, 33, 59], ⟨568, true, (194301/500000)⟩⟩, ⟨.polynomial 107, [11, 55], ⟨378, true, (23297/125000)⟩⟩, ⟨.polynomial 108, [4, 55], ⟨179, true, (190037/1000000)⟩⟩, ⟨.polynomial 53, [52, 77], ⟨589, true, (64667/500000)⟩⟩]
def state113 : List Endpoint := [⟨589, true, (64667/500000)⟩, ⟨179, true, (190037/1000000)⟩, ⟨378, true, (23297/125000)⟩, ⟨568, true, (194301/500000)⟩, ⟨469, true, (197813/500000)⟩, ⟨135, true, (258457/500000)⟩, ⟨129, true, (400431/1000000)⟩, ⟨258, true, (44093/100000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 109, [25], ⟨134, false, (790539/1000000)⟩⟩, ⟨.polynomial 110, [32], ⟨135, false, (20173/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [95, 36, 110, 114, 15, 56, 54], ⟨146, true, (50251/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [96, 37, 111, 115, 113, 48, 62], ⟨467, true, (117509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [96, 108, 32, 116, 59, 14, 57], ⟨356, true, (199439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [97, 109, 33, 117, 61, 38, 104], ⟨367, true, (169551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [98, 110, 34, 118, 49, 112, 66], ⟨567, true, (29357/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,5, false⟩, [97, 2, 57, 118, 97], ⟨56, false, (349999/1000000)⟩⟩]
def state114 : List Endpoint := [⟨56, false, (349999/1000000)⟩, ⟨567, true, (29357/250000)⟩, ⟨367, true, (169551/1000000)⟩, ⟨356, true, (199439/500000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨146, true, (50251/125000)⟩, ⟨135, false, (20173/25000)⟩, ⟨134, false, (790539/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [97, 48, 116, 119, 63, 19], ⟨56, true, (218999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [98, 49, 117, 120, 99, 56], ⟨356, false, (129389/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [99, 50, 118, 121, 54, 63, 10], ⟨569, true, (161849/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [98, 47, 54, 121, 119, 72, 14], ⟨678, true, (9653/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [97, 48, 118, 57, 116, 16, 1], ⟨679, true, (79291/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [97, 10, 118, 61, 97], ⟨246, false, (344861/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [94, 52, 118, 119, 68, 22], ⟨246, true, (108509/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [95, 53, 119, 120, 99, 57], ⟨146, false, (258663/500000)⟩⟩]
def state115 : List Endpoint := [⟨146, false, (258663/500000)⟩, ⟨246, true, (108509/500000)⟩, ⟨246, false, (344861/1000000)⟩, ⟨679, true, (79291/500000)⟩, ⟨678, true, (9653/62500)⟩, ⟨569, true, (161849/1000000)⟩, ⟨356, false, (129389/250000)⟩, ⟨56, true, (218999/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨146, false, (258663/500000)⟩, ⟨246, true, (108509/500000)⟩, ⟨246, false, (344861/1000000)⟩, ⟨679, true, (79291/500000)⟩, ⟨678, true, (9653/62500)⟩, ⟨356, false, (129389/250000)⟩, ⟨56, true, (218999/1000000)⟩, ⟨56, false, (349999/1000000)⟩, ⟨567, true, (29357/250000)⟩, ⟨367, true, (169551/1000000)⟩, ⟨356, true, (199439/500000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨146, true, (50251/125000)⟩, ⟨135, false, (20173/25000)⟩, ⟨134, false, (790539/1000000)⟩, ⟨179, true, (190037/1000000)⟩, ⟨378, true, (23297/125000)⟩, ⟨135, true, (258457/500000)⟩, ⟨129, true, (400431/1000000)⟩, ⟨258, true, (44093/100000)⟩, ⟨123, true, (285749/1000000)⟩, ⟨235, true, (364229/1000000)⟩, ⟨49, true, (221237/500000)⟩, ⟨14, true, (93669/250000)⟩, ⟨38, true, (394631/1000000)⟩, ⟨13, true, (57593/200000)⟩, ⟨34, true, (489033/1000000)⟩, ⟨29, true, (173093/500000)⟩, ⟨157, true, (194139/1000000)⟩, ⟨347, true, (22847/125000)⟩, ⟨137, true, (9191/40000)⟩, ⟨167, true, (88727/500000)⟩, ⟨145, true, (209461/1000000)⟩, ⟨279, true, (198649/1000000)⟩, ⟨256, true, (4309/31250)⟩, ⟨17, true, (47169/250000)⟩, ⟨78, true, (202003/1000000)⟩, ⟨345, true, (4827/25000)⟩, ⟨46, true, (17843/125000)⟩, ⟨479, true, (15011/125000)⟩, ⟨578, true, (117319/1000000)⟩, ⟨236, true, (99749/1000000)⟩, ⟨16, true, (20393/200000)⟩, ⟨149, true, (6003/31250)⟩, ⟨59, true, (135037/1000000)⟩, ⟨248, true, (139521/1000000)⟩, ⟨148, true, (37897/125000)⟩, ⟨359, true, (151859/500000)⟩, ⟨124, true, (367553/500000)⟩, ⟨35, true, (367739/500000)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨158, false, (692333954903/1000000000000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨349, false, (342903064523/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨39, false, (51109149/64000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨34, false, (98165203117/125000000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 51, 53, 55, 57, 58, 60, 62, 68, 69, 70, 71, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [14, 71, 30, 29, 47, 72, 70], ⟨579, true, (117789/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [55, 40, 75, 30, 42, 2, 80], ⟨267, true, (110999/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 30, 32, 78, 79, 75, 48], ⟨478, true, (117223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 11, 12, 79, 52, 9], ⟨57, true, (12889/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 12, 13, 80, 28, 65, 87], ⟨78, false, (92107/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [10, 13, 14, 81, 10], ⟨367, false, (38391/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 37, 17, 77, 54, 7], ⟨247, true, (20599/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 38, 18, 78, 65, 25, 86], ⟨279, false, (2153/6250)⟩⟩]
def state116 : List Endpoint := [⟨279, false, (2153/6250)⟩, ⟨247, true, (20599/100000)⟩, ⟨367, false, (38391/125000)⟩, ⟨78, false, (92107/250000)⟩, ⟨57, true, (12889/62500)⟩, ⟨478, true, (117223/1000000)⟩, ⟨267, true, (110999/1000000)⟩, ⟨579, true, (117789/1000000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [8, 39, 19, 79, 8], ⟨167, false, (306817/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [61, 78, 49, 37, 58, 34, 33], ⟨37, true, (377989/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 79, 50, 38, 16, 52, 93], ⟨67, true, (27861/250000)⟩⟩, ⟨.polynomial 57, [0, 19], ⟨35, true, (367861/500000)⟩⟩, ⟨.polynomial 58, [10, 23], ⟨124, true, (367679/500000)⟩⟩, ⟨.polynomial 83, [100, 51, 14], ⟨24, true, (226381/500000)⟩⟩, ⟨.polynomial 85, [10, 50, 54], ⟨58, true, (262773/500000)⟩⟩, ⟨.polynomial 86, [8, 48, 54], ⟨249, true, (524727/1000000)⟩⟩]
def state117 : List Endpoint := [⟨249, true, (524727/1000000)⟩, ⟨58, true, (262773/500000)⟩, ⟨24, true, (226381/500000)⟩, ⟨124, true, (367679/500000)⟩, ⟨35, true, (367861/500000)⟩, ⟨67, true, (27861/250000)⟩, ⟨37, true, (377989/1000000)⟩, ⟨167, false, (306817/1000000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 87, [96, 14, 47], ⟨127, true, (381453/1000000)⟩⟩, ⟨.polynomial 67, [93, 91, 16], ⟨359, true, (303789/1000000)⟩⟩, ⟨.polynomial 68, [89, 15, 87], ⟨148, true, (303223/1000000)⟩⟩, ⟨.polynomial 69, [30, 58, 22], ⟨469, true, (396179/1000000)⟩⟩, ⟨.polynomial 70, [28, 60, 24], ⟨568, true, (77839/200000)⟩⟩, ⟨.polynomial 3, [9, 105, 46, 65, 84], ⟨15, true, (134373/1000000)⟩⟩, ⟨.polynomial 4, [10, 105, 108, 7, 86], ⟨56, true, (219103/1000000)⟩⟩, ⟨.polynomial 5, [43, 68, 105, 10, 79], ⟨234, true, (34871/250000)⟩⟩]
def state118 : List Endpoint := [⟨234, true, (34871/250000)⟩, ⟨56, true, (219103/1000000)⟩, ⟨15, true, (134373/1000000)⟩, ⟨568, true, (77839/200000)⟩, ⟨469, true, (396179/1000000)⟩, ⟨148, true, (303223/1000000)⟩, ⟨359, true, (303789/1000000)⟩, ⟨127, true, (381453/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 7, [11, 103, 8, 104, 79], ⟨246, true, (21713/100000)⟩⟩, ⟨.polynomial 9, [13, 102, 49, 62, 91], ⟨358, true, (3683/20000)⟩⟩, ⟨.polynomial 10, [51, 0, 50, 43, 91], ⟨138, true, (76323/250000)⟩⟩, ⟨.polynomial 12, [53, 8, 50, 104, 41], ⟨48, true, (231653/1000000)⟩⟩, ⟨.polynomial 13, [4, 9, 15, 105, 42], ⟨248, true, (140009/1000000)⟩⟩, ⟨.polynomial 71, [16, 40, 4, 100, 29], ⟨247, true, (206067/1000000)⟩⟩, ⟨.polynomial 15, [18, 100, 8, 12, 43], ⟨59, true, (67691/500000)⟩⟩, ⟨.polynomial 72, [19, 39, 8, 107, 36], ⟨57, true, (103149/500000)⟩⟩]
def state119 : List Endpoint := [⟨57, true, (103149/500000)⟩, ⟨59, true, (67691/500000)⟩, ⟨247, true, (206067/1000000)⟩, ⟨248, true, (140009/1000000)⟩, ⟨48, true, (231653/1000000)⟩, ⟨138, true, (76323/250000)⟩, ⟨358, true, (3683/20000)⟩, ⟨246, true, (21713/100000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def kept120 : List Endpoint := [⟨57, true, (103149/500000)⟩, ⟨59, true, (67691/500000)⟩, ⟨247, true, (206067/1000000)⟩, ⟨248, true, (140009/1000000)⟩, ⟨48, true, (231653/1000000)⟩, ⟨138, true, (76323/250000)⟩, ⟨358, true, (3683/20000)⟩, ⟨568, true, (77839/200000)⟩, ⟨469, true, (396179/1000000)⟩, ⟨148, true, (303223/1000000)⟩, ⟨359, true, (303789/1000000)⟩, ⟨127, true, (381453/1000000)⟩, ⟨24, true, (226381/500000)⟩, ⟨124, true, (367679/500000)⟩, ⟨35, true, (367861/500000)⟩, ⟨37, true, (377989/1000000)⟩, ⟨167, false, (306817/1000000)⟩, ⟨279, false, (2153/6250)⟩, ⟨367, false, (38391/125000)⟩, ⟨78, false, (92107/250000)⟩, ⟨478, true, (117223/1000000)⟩, ⟨579, true, (117789/1000000)⟩, ⟨246, false, (344861/1000000)⟩, ⟨679, true, (79291/500000)⟩, ⟨678, true, (9653/62500)⟩, ⟨56, false, (349999/1000000)⟩, ⟨567, true, (29357/250000)⟩, ⟨356, true, (199439/500000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨146, true, (50251/125000)⟩, ⟨135, false, (20173/25000)⟩, ⟨134, false, (790539/1000000)⟩, ⟨179, true, (190037/1000000)⟩, ⟨378, true, (23297/125000)⟩, ⟨129, true, (400431/1000000)⟩, ⟨258, true, (44093/100000)⟩, ⟨123, true, (285749/1000000)⟩, ⟨235, true, (364229/1000000)⟩, ⟨49, true, (221237/500000)⟩, ⟨14, true, (93669/250000)⟩, ⟨38, true, (394631/1000000)⟩, ⟨34, true, (489033/1000000)⟩, ⟨29, true, (173093/500000)⟩, ⟨157, true, (194139/1000000)⟩, ⟨347, true, (22847/125000)⟩, ⟨145, true, (209461/1000000)⟩, ⟨256, true, (4309/31250)⟩, ⟨17, true, (47169/250000)⟩, ⟨46, true, (17843/125000)⟩, ⟨149, true, (6003/31250)⟩, ⟨156, false, (249973/500000)⟩, ⟨346, false, (1551/3125)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨128, false, (194029615639/250000000000)⟩, ⟨125, false, (196823366573/250000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨45, false, (680060468697/1000000000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (509901738037/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked120 : references state119 [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31, 34, 35, 36, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 64, 66, 67, 70, 75, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 120, 121] = some kept120 := by decide +kernel

def steps120 : List Step := [⟨.polynomial 126, [36, 49, 34, 74, 57], ⟨139, true, (154233/500000)⟩⟩, ⟨.polynomial 19, [14, 67, 35, 46, 56], ⟨149, true, (967/5000)⟩⟩, ⟨.polynomial 92, [82, 31, 50, 73, 53], ⟨16, true, (4083/40000)⟩⟩, ⟨.polynomial 73, [83, 10, 81, 30, 28], ⟨368, true, (104701/500000)⟩⟩, ⟨.polynomial 93, [50, 75, 80, 31, 54], ⟨236, true, (99849/1000000)⟩⟩, ⟨.polynomial 74, [81, 13, 80, 34, 27], ⟨169, true, (861/4000)⟩⟩, ⟨.polynomial 112, [78, 30, 39, 32, 24], ⟨578, true, (118027/1000000)⟩⟩, ⟨.polynomial 113, [74, 33, 35, 50, 23], ⟨457, true, (109947/1000000)⟩⟩]
def state120 : List Endpoint := [⟨457, true, (109947/1000000)⟩, ⟨578, true, (118027/1000000)⟩, ⟨169, true, (861/4000)⟩, ⟨236, true, (99849/1000000)⟩, ⟨368, true, (104701/500000)⟩, ⟨16, true, (4083/40000)⟩, ⟨149, true, (967/5000)⟩, ⟨139, true, (154233/500000)⟩] ++ kept120
theorem checked120 : replayWithCorners facts clauses kept120 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 94, [75, 31, 36, 40, 24], ⟨479, true, (120851/1000000)⟩⟩, ⟨.polynomial 76, [55, 49, 16, 92, 44, 89, 71], ⟨268, true, (9771/62500)⟩⟩, ⟨.polynomial 23, [47, 89, 82, 22, 87, 51, 70], ⟨237, true, (89301/500000)⟩⟩, ⟨.polynomial 24, [24, 89, 20, 92, 14, 8, 65], ⟨46, true, (8929/62500)⟩⟩, ⟨.polynomial 95, [81, 27, 18, 91, 85, 12, 31], ⟨345, true, (193971/1000000)⟩⟩, ⟨.polynomial 123, [22, 28, 18, 92, 86, 60, 44], ⟨78, true, (101547/500000)⟩⟩, ⟨.polynomial 127, [41, 0, 40, 54, 86, 92, 73], ⟨367, true, (8501/50000)⟩⟩, ⟨.polynomial 29, [3, 49, 23, 97, 53, 91, 72], ⟨69, true, (160979/1000000)⟩⟩]
def state121 : List Endpoint := [⟨69, true, (160979/1000000)⟩, ⟨367, true, (8501/50000)⟩, ⟨78, true, (101547/500000)⟩, ⟨345, true, (193971/1000000)⟩, ⟨46, true, (8929/62500)⟩, ⟨237, true, (89301/500000)⟩, ⟨268, true, (9771/62500)⟩, ⟨479, true, (120851/1000000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨69, true, (160979/1000000)⟩, ⟨367, true, (8501/50000)⟩, ⟨78, true, (101547/500000)⟩, ⟨345, true, (193971/1000000)⟩, ⟨237, true, (89301/500000)⟩, ⟨268, true, (9771/62500)⟩, ⟨479, true, (120851/1000000)⟩, ⟨457, true, (109947/1000000)⟩, ⟨578, true, (118027/1000000)⟩, ⟨169, true, (861/4000)⟩, ⟨236, true, (99849/1000000)⟩, ⟨368, true, (104701/500000)⟩, ⟨16, true, (4083/40000)⟩, ⟨149, true, (967/5000)⟩, ⟨139, true, (154233/500000)⟩, ⟨57, true, (103149/500000)⟩, ⟨59, true, (67691/500000)⟩, ⟨247, true, (206067/1000000)⟩, ⟨48, true, (231653/1000000)⟩, ⟨358, true, (3683/20000)⟩, ⟨148, true, (303223/1000000)⟩, ⟨359, true, (303789/1000000)⟩, ⟨127, true, (381453/1000000)⟩, ⟨124, true, (367679/500000)⟩, ⟨35, true, (367861/500000)⟩, ⟨279, false, (2153/6250)⟩, ⟨478, true, (117223/1000000)⟩, ⟨579, true, (117789/1000000)⟩, ⟨679, true, (79291/500000)⟩, ⟨567, true, (29357/250000)⟩, ⟨467, true, (117509/1000000)⟩, ⟨146, true, (50251/125000)⟩, ⟨135, false, (20173/25000)⟩, ⟨129, true, (400431/1000000)⟩, ⟨14, true, (93669/250000)⟩, ⟨38, true, (394631/1000000)⟩, ⟨29, true, (173093/500000)⟩, ⟨347, true, (22847/125000)⟩, ⟨389, false, (293684189951/500000000000)⟩, ⟨129, false, (539712683127/1000000000000)⟩, ⟨249, false, (95297663093/125000000000)⟩, ⟨124, false, (839869/1000000)⟩, ⟨245, false, (80621849387/125000000000)⟩, ⟨58, false, (799899740757/1000000000000)⟩, ⟨38, false, (133838718401/250000000000)⟩, ⟨35, false, (841877/1000000)⟩, ⟨29, false, (523815522783/1000000000000)⟩, ⟨28, false, (129743871117/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 25, 26, 27, 29, 30, 33, 36, 37, 39, 42, 44, 45, 46, 50, 55, 56, 58, 60, 68, 69, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.polynomial 124, [49, 4, 14, 59, 21, 22, 32], ⟨279, true, (39949/200000)⟩⟩, ⟨.polynomial 96, [50, 18, 14, 60, 52, 23, 26], ⟨145, true, (105413/500000)⟩⟩, ⟨.polynomial 128, [36, 1, 52, 38, 63, 35, 42], ⟨17, true, (94621/500000)⟩⟩, ⟨.polynomial 97, [34, 2, 33, 36, 53, 60, 43], ⟨167, true, (178391/1000000)⟩⟩, ⟨.polynomial 99, [27, 57, 17, 8, 37, 41, 44], ⟨137, true, (231011/1000000)⟩⟩, ⟨.polynomial 33, [29, 31, 24, 66, 40, 12, 48], ⟨347, true, (18347/100000)⟩⟩, ⟨.polynomial 34, [29, 33, 19, 65, 39, 13, 46], ⟨157, true, (97477/500000)⟩⟩, ⟨.polynomial 39, [70, 67, 12], ⟨28, true, (5349/15625)⟩⟩]
def state122 : List Endpoint := [⟨28, true, (5349/15625)⟩, ⟨157, true, (97477/500000)⟩, ⟨347, true, (18347/100000)⟩, ⟨137, true, (231011/1000000)⟩, ⟨167, true, (178391/1000000)⟩, ⟨17, true, (94621/500000)⟩, ⟨145, true, (105413/500000)⟩, ⟨279, true, (39949/200000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 40, [71, 8, 65], ⟨29, true, (346979/1000000)⟩⟩, ⟨.polynomial 101, [71, 21, 63], ⟨13, true, (11523/40000)⟩⟩, ⟨.polynomial 42, [72, 70, 21], ⟨38, true, (197701/500000)⟩⟩, ⟨.polynomial 119, [72, 26, 18], ⟨45, true, (81849/200000)⟩⟩, ⟨.polynomial 44, [73, 9, 62], ⟨14, true, (187621/500000)⟩⟩, ⟨.polynomial 45, [28, 15, 21], ⟨58, true, (527419/1000000)⟩⟩, ⟨.polynomial 46, [18, 73, 69], ⟨235, true, (182301/500000)⟩⟩, ⟨.polynomial 102, [25, 73, 69], ⟨123, true, (285849/1000000)⟩⟩]
def state123 : List Endpoint := [⟨123, true, (285849/1000000)⟩, ⟨235, true, (182301/500000)⟩, ⟨58, true, (527419/1000000)⟩, ⟨14, true, (187621/500000)⟩, ⟨45, true, (81849/200000)⟩, ⟨38, true, (197701/500000)⟩, ⟨13, true, (11523/40000)⟩, ⟨29, true, (346979/1000000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.polynomial 47, [33, 75, 23], ⟨245, true, (204507/500000)⟩⟩, ⟨.polynomial 79, [34, 16, 23], ⟨249, true, (526663/1000000)⟩⟩, ⟨.polynomial 49, [76, 75, 27], ⟨129, true, (321/800)⟩⟩, ⟨.polynomial 129, [26, 49, 48], ⟨456, true, (86221/250000)⟩⟩, ⟨.polynomial 105, [50, 26, 48], ⟨469, true, (198471/500000)⟩⟩, ⟨.polynomial 53, [42, 59], ⟨589, true, (32341/250000)⟩⟩, ⟨.polynomial 109, [20], ⟨134, false, (394587/500000)⟩⟩, ⟨.polynomial 110, [26], ⟨135, false, (806029/1000000)⟩⟩]
def state124 : List Endpoint := [⟨135, false, (806029/1000000)⟩, ⟨134, false, (394587/500000)⟩, ⟨589, true, (32341/250000)⟩, ⟨469, true, (198471/500000)⟩, ⟨456, true, (86221/250000)⟩, ⟨129, true, (321/800)⟩, ⟨249, true, (526663/1000000)⟩, ⟨245, true, (204507/500000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def steps125 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 29, 84, 87, 85, 41, 50], ⟨467, true, (58801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [71, 82, 25, 88, 40, 84, 52], ⟨567, true, (29379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [70, 37, 86, 88, 50, 12], ⟨56, true, (54857/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [71, 38, 87, 89, 72, 46], ⟨356, false, (32337/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [72, 39, 88, 90, 44, 49, 6], ⟨569, true, (81009/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [71, 36, 88, 46, 86, 8, 0], ⟨679, true, (39719/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [69, 39, 87, 88, 53, 12], ⟨246, true, (217463/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [70, 40, 88, 89, 72, 44], ⟨146, false, (258551/500000)⟩⟩]
def state125 : List Endpoint := [⟨146, false, (258551/500000)⟩, ⟨246, true, (217463/1000000)⟩, ⟨679, true, (39719/250000)⟩, ⟨569, true, (81009/500000)⟩, ⟨356, false, (32337/62500)⟩, ⟨56, true, (54857/250000)⟩, ⟨567, true, (29379/250000)⟩, ⟨467, true, (58801/500000)⟩] ++ state124
theorem checked125 : replayWithCorners facts clauses state124 steps125 = some state125 := by
  decide +kernel

def kept126 : List Endpoint := [⟨146, false, (258551/500000)⟩, ⟨246, true, (217463/1000000)⟩, ⟨679, true, (39719/250000)⟩, ⟨356, false, (32337/62500)⟩, ⟨56, true, (54857/250000)⟩, ⟨567, true, (29379/250000)⟩, ⟨467, true, (58801/500000)⟩, ⟨135, false, (806029/1000000)⟩, ⟨134, false, (394587/500000)⟩, ⟨456, true, (86221/250000)⟩, ⟨129, true, (321/800)⟩, ⟨245, true, (204507/500000)⟩, ⟨123, true, (285849/1000000)⟩, ⟨235, true, (182301/500000)⟩, ⟨14, true, (187621/500000)⟩, ⟨45, true, (81849/200000)⟩, ⟨38, true, (197701/500000)⟩, ⟨13, true, (11523/40000)⟩, ⟨29, true, (346979/1000000)⟩, ⟨28, true, (5349/15625)⟩, ⟨157, true, (97477/500000)⟩, ⟨347, true, (18347/100000)⟩, ⟨137, true, (231011/1000000)⟩, ⟨167, true, (178391/1000000)⟩, ⟨367, true, (8501/50000)⟩, ⟨236, true, (99849/1000000)⟩, ⟨48, true, (231653/1000000)⟩, ⟨148, true, (303223/1000000)⟩, ⟨359, true, (303789/1000000)⟩, ⟨124, true, (367679/500000)⟩, ⟨35, true, (367861/500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked126 : references state125 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 42, 50, 52, 53, 55, 56, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 96] = some kept126 := by decide +kernel

def steps126 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [8, 33, 22, 21, 28, 34, 32], ⟨579, true, (1473/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [8, 21, 23, 38, 39, 36, 28], ⟨478, true, (23451/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [5, 7, 26, 39, 32, 6], ⟨57, true, (206547/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 26, 9, 36, 32, 4], ⟨247, true, (206349/1000000)⟩⟩]
def state126 : List Endpoint := [⟨247, true, (206349/1000000)⟩, ⟨57, true, (206547/1000000)⟩, ⟨478, true, (23451/200000)⟩, ⟨579, true, (1473/12500)⟩] ++ kept126
theorem checked126 : replayWithCorners facts clauses kept126 steps126 = some state126 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-197701/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-367861/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-231653/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-187621/500000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-182301/500000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-367679/500000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-321/800),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-303789/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-303223/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-39719/250000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6]), (1,[1])]
def factor29 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-5349/15625),[])]
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-11523/40000),[])]
def factor31 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-23451/200000),[])]
def factor32 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-1473/12500),[])]
def factor33 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-346979/1000000),[])]
def factor35 : Polynomial := [((118151/200000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor36 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-285849/1000000),[])]
def factor37 : Polynomial := [((295493/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor38 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor39 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-99849/1000000),[])]
def factor40 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((163779/250000),[]), (1,[3, 6])]
def factor41 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-217463/1000000),[])]
def factor42 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-206349/1000000),[])]
def factor43 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-206547/1000000),[])]
def factor44 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-58801/500000),[])]
def factor45 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-29379/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state126, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (197701/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((197701/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (367861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((367861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (231653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((231653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (187621/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((187621/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (182301/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((182301/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (367679/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((367679/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (321/800)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((321/800):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (303789/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((303789/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (303223/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((303223/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (39719/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((39719/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨28, true, (5349/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((5349/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (11523/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((11523/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (23451/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((23451/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (1473/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((1473/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (346979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((346979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (81849/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((81849/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (285849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((285849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (204507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((204507/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (99849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((99849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (86221/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((86221/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (217463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((217463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (206349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((206349/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (206547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((206547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (58801/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((58801/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (29379/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((29379/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((113953/500000),(15301/62500)), ((268553/1000000),(408451/1000000)), ((140611/200000),(375577/500000)), ((698491/1000000),(73727/100000)), ((729413/1000000),(30657/40000)), ((143803/200000),(186819/250000)), ((6767/25000),(151933/500000)), ((811/3125),(269589/1000000)), ((596369/1000000),(666859/1000000)), ((280189/500000),(648309/1000000)), ((976317/1000000),1), ((192651/500000),(222919/500000)), ((79687/200000),(435447/1000000)), ((98643/100000),1)]

def box0 : Box := [((29657/200000),(464627/1000000)), ((214709/1000000),(19091/40000)), ((63171/100000),(841877/1000000)), ((279331/500000),(839869/1000000)), ((498873/1000000),(841877/1000000)), ((319967/500000),(839869/1000000)), ((214709/1000000),(427497/1000000)), ((90257/500000),(422871/1000000)), ((436499/1000000),(150829/200000)), ((214427/500000),(750861/1000000)), ((825067/1000000),1), ((327009/1000000),(542953/1000000)), ((358473/1000000),(136773/250000)), ((414841/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(29657/200000)⟩, ⟨1,11,true,(327009/1000000)⟩, ⟨2,2,true,(63171/100000)⟩, ⟨3,3,true,(279331/500000)⟩, ⟨4,0,false,(464627/1000000)⟩, ⟨5,1,false,(19091/40000)⟩, ⟨6,5,true,(319967/500000)⟩, ⟨7,12,true,(358473/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((29657/200000),(464627/1000000)), ((214709/1000000),(19091/40000)), ((63171/100000),(102333/125000)), ((301607/500000),(839869/1000000)), ((126031/200000),(841877/1000000)), ((319967/500000),(161523/200000)), ((214709/1000000),(427497/1000000)), ((90257/500000),(422871/1000000)), ((436499/1000000),(150829/200000)), ((214427/500000),(750861/1000000)), ((885837/1000000),1), ((327009/1000000),(268323/500000)), ((358473/1000000),(67261/125000)), ((414841/500000),1)]
def cutGroup1 : List Cut := [⟨8,2,false,(102333/125000)⟩, ⟨8,3,true,(579527/1000000)⟩, ⟨8,10,true,(885837/1000000)⟩, ⟨9,4,true,(126031/200000)⟩, ⟨9,12,false,(67261/125000)⟩, ⟨10,3,true,(301607/500000)⟩, ⟨10,11,false,(268323/500000)⟩, ⟨11,5,false,(161523/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((29657/200000),(464627/1000000)), ((214709/1000000),(19091/40000)), ((63171/100000),(102333/125000)), ((301607/500000),(839869/1000000)), ((126031/200000),(841877/1000000)), ((319967/500000),(161523/200000)), ((111439/500000),(102187/250000)), ((184451/1000000),(80483/200000)), ((113037/250000),(371409/500000)), ((214427/500000),(36947/50000)), ((885837/1000000),1), ((327009/1000000),(268323/500000)), ((358473/1000000),(67261/125000)), ((451859/500000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(451859/500000)⟩, ⟨12,8,true,(113037/250000)⟩, ⟨13,9,false,(36947/50000)⟩, ⟨14,7,true,(184451/1000000)⟩, ⟨15,7,false,(80483/200000)⟩, ⟨16,6,true,(111439/500000)⟩, ⟨17,6,false,(102187/250000)⟩, ⟨18,8,false,(371409/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((2406/15625),(464627/1000000)), ((214709/1000000),(19091/40000)), ((63171/100000),(161299/200000)), ((301607/500000),(792421/1000000)), ((126031/200000),(161299/200000)), ((319967/500000),(161523/200000)), ((111439/500000),(102187/250000)), ((184451/1000000),(80483/200000)), ((511201/1000000),(371409/500000)), ((120629/250000),(36947/50000)), ((885837/1000000),1), ((327009/1000000),(268323/500000)), ((358473/1000000),(67261/125000)), ((451859/500000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(511201/1000000)⟩, ⟨20,9,true,(120629/250000)⟩, ⟨21,3,false,(161523/200000)⟩, ⟨22,4,false,(102333/125000)⟩, ⟨23,0,true,(2406/15625)⟩, ⟨24,2,false,(161299/200000)⟩, ⟨25,4,false,(161299/200000)⟩, ⟨26,3,false,(792421/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((4123/25000),(417179/1000000)), ((111439/500000),(19091/40000)), ((674301/1000000),(161299/200000)), ((301607/500000),(792421/1000000)), ((126031/200000),(161299/200000)), ((319967/500000),(792421/1000000)), ((111439/500000),(102187/250000)), ((184451/1000000),(80483/200000)), ((511201/1000000),(371409/500000)), ((120629/250000),(36947/50000)), ((885837/1000000),1), ((355043/1000000),(268323/500000)), ((358473/1000000),(67261/125000)), ((451859/500000),1)]
def cutGroup4 : List Cut := [⟨27,5,false,(792421/1000000)⟩, ⟨28,1,true,(111439/500000)⟩, ⟨0,0,true,(159351/1000000)⟩, ⟨29,0,true,(4123/25000)⟩, ⟨1,11,true,(355043/1000000)⟩, ⟨2,2,true,(674301/1000000)⟩, ⟨30,0,false,(108807/250000)⟩, ⟨4,0,false,(417179/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((4123/25000),(417179/1000000)), ((111439/500000),(441893/1000000)), ((674301/1000000),(78737/100000)), ((320291/500000),(792421/1000000)), ((338039/500000),(161299/200000)), ((690177/1000000),(792421/1000000)), ((111439/500000),(102187/250000)), ((184451/1000000),(80483/200000)), ((511201/1000000),(371409/500000)), ((120629/250000),(36947/50000)), ((937591/1000000),1), ((355043/1000000),(253441/500000)), ((76601/200000),(67261/125000)), ((451859/500000),1)]
def cutGroup5 : List Cut := [⟨5,1,false,(441893/1000000)⟩, ⟨6,5,true,(690177/1000000)⟩, ⟨7,12,true,(76601/200000)⟩, ⟨8,2,false,(78737/100000)⟩, ⟨8,3,true,(320291/500000)⟩, ⟨8,10,true,(937591/1000000)⟩, ⟨8,11,false,(253441/500000)⟩, ⟨9,4,true,(338039/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4123/25000),(417179/1000000)), ((111439/500000),(441893/1000000)), ((674301/1000000),(78737/100000)), ((81167/125000),(792421/1000000)), ((85397/125000),(161299/200000)), ((690177/1000000),(780397/1000000)), ((111439/500000),(102187/250000)), ((184451/1000000),(80483/200000)), ((511201/1000000),(365957/500000)), ((120629/250000),(721741/1000000)), ((937591/1000000),1), ((355043/1000000),(244599/500000)), ((76601/200000),(251353/500000)), ((7621/8000),1)]
def cutGroup6 : List Cut := [⟨9,12,false,(251353/500000)⟩, ⟨10,3,true,(81167/125000)⟩, ⟨10,11,false,(244599/500000)⟩, ⟨11,4,true,(85397/125000)⟩, ⟨11,5,false,(780397/1000000)⟩, ⟨11,13,true,(7621/8000)⟩, ⟨31,8,false,(365957/500000)⟩, ⟨32,9,false,(721741/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4123/25000),(417179/1000000)), ((3778/15625),(441893/1000000)), ((674301/1000000),(78737/100000)), ((81167/125000),(792421/1000000)), ((85397/125000),(161299/200000)), ((690177/1000000),(780397/1000000)), ((7533/31250),(185199/500000)), ((197419/1000000),(353617/1000000)), ((1747/3125),(141537/200000)), ((120629/250000),(348099/500000)), ((937591/1000000),1), ((355043/1000000),(244599/500000)), ((76601/200000),(251353/500000)), ((7621/8000),1)]
def cutGroup7 : List Cut := [⟨13,9,false,(348099/500000)⟩, ⟨14,7,true,(197419/1000000)⟩, ⟨15,7,false,(353617/1000000)⟩, ⟨16,6,true,(7533/31250)⟩, ⟨17,1,true,(3778/15625)⟩, ⟨17,6,false,(185199/500000)⟩, ⟨18,8,false,(141537/200000)⟩, ⟨19,8,true,(1747/3125)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((170461/1000000),(417179/1000000)), ((3778/15625),(441893/1000000)), ((85397/125000),(781359/1000000)), ((81167/125000),(780397/1000000)), ((85397/125000),(78737/100000)), ((690177/1000000),(780397/1000000)), ((7533/31250),(185199/500000)), ((197419/1000000),(353617/1000000)), ((114311/200000),(141537/200000)), ((536411/1000000),(348099/500000)), ((937591/1000000),1), ((355043/1000000),(486859/1000000)), ((76601/200000),(251353/500000)), ((7621/8000),1)]
def cutGroup8 : List Cut := [⟨20,9,true,(536411/1000000)⟩, ⟨33,8,true,(114311/200000)⟩, ⟨21,3,false,(780397/1000000)⟩, ⟨22,2,true,(85397/125000)⟩, ⟨22,4,false,(78737/100000)⟩, ⟨23,0,true,(170461/1000000)⟩, ⟨24,2,false,(781359/1000000)⟩, ⟨24,11,false,(486859/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((113953/500000),(417179/1000000)), ((250913/1000000),(441893/1000000)), ((85397/125000),(781359/1000000)), ((81167/125000),(38327/50000)), ((85397/125000),(781359/1000000)), ((690177/1000000),(38327/50000)), ((7533/31250),(185199/500000)), ((197419/1000000),(353617/1000000)), ((114311/200000),(141537/200000)), ((536411/1000000),(348099/500000)), ((937591/1000000),1), ((192651/500000),(486859/1000000)), ((76601/200000),(120297/250000)), ((7621/8000),1)]
def cutGroup9 : List Cut := [⟨25,4,false,(781359/1000000)⟩, ⟨26,3,false,(38327/50000)⟩, ⟨27,5,false,(38327/50000)⟩, ⟨27,12,false,(120297/250000)⟩, ⟨0,0,true,(4309/25000)⟩, ⟨29,0,true,(113953/500000)⟩, ⟨34,1,true,(250913/1000000)⟩, ⟨1,11,true,(192651/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((113953/500000),(195649/500000)), ((250913/1000000),(408451/1000000)), ((140611/200000),(781359/1000000)), ((81167/125000),(759027/1000000)), ((85397/125000),(387319/500000)), ((143803/200000),(38327/50000)), ((7533/31250),(185199/500000)), ((197419/1000000),(353617/1000000)), ((114311/200000),(141537/200000)), ((536411/1000000),(348099/500000)), ((937591/1000000),1), ((192651/500000),(486859/1000000)), ((76601/200000),(120297/250000)), ((7621/8000),1)]
def cutGroup10 : List Cut := [⟨2,2,true,(140611/200000)⟩, ⟨30,0,false,(12433/31250)⟩, ⟨35,3,false,(759027/1000000)⟩, ⟨4,0,false,(195649/500000)⟩, ⟨5,1,false,(416757/1000000)⟩, ⟨36,1,false,(408451/1000000)⟩, ⟨37,4,false,(387319/500000)⟩, ⟨6,5,true,(143803/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((113953/500000),(195649/500000)), ((250913/1000000),(408451/1000000)), ((140611/200000),(375577/500000)), ((698491/1000000),(759027/1000000)), ((69979/100000),(30657/40000)), ((143803/200000),(38327/50000)), ((7533/31250),(185199/500000)), ((197419/1000000),(353617/1000000)), ((114311/200000),(141537/200000)), ((536411/1000000),(348099/500000)), ((976317/1000000),1), ((192651/500000),(222919/500000)), ((79687/200000),(470849/1000000)), ((7621/8000),1)]
def cutGroup11 : List Cut := [⟨7,12,true,(79687/200000)⟩, ⟨8,2,false,(375577/500000)⟩, ⟨8,3,true,(698491/1000000)⟩, ⟨8,10,true,(976317/1000000)⟩, ⟨8,11,false,(222919/500000)⟩, ⟨9,4,true,(69979/100000)⟩, ⟨9,12,false,(470849/1000000)⟩, ⟨38,4,false,(30657/40000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((113953/500000),(195649/500000)), ((250913/1000000),(408451/1000000)), ((140611/200000),(375577/500000)), ((698491/1000000),(73727/100000)), ((729413/1000000),(30657/40000)), ((143803/200000),(186819/250000)), ((7533/31250),(151933/500000)), ((199601/1000000),(269589/1000000)), ((114311/200000),(141537/200000)), ((536411/1000000),(348099/500000)), ((976317/1000000),1), ((192651/500000),(222919/500000)), ((79687/200000),(435447/1000000)), ((98643/100000),1)]
def cutGroup12 : List Cut := [⟨11,4,true,(729413/1000000)⟩, ⟨11,5,false,(186819/250000)⟩, ⟨11,12,false,(435447/1000000)⟩, ⟨11,13,true,(98643/100000)⟩, ⟨39,7,true,(199601/1000000)⟩, ⟨40,3,false,(73727/100000)⟩, ⟨40,6,false,(151933/500000)⟩, ⟨40,7,false,(269589/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((113953/500000),(195649/500000)), ((268553/1000000),(408451/1000000)), ((140611/200000),(375577/500000)), ((698491/1000000),(73727/100000)), ((729413/1000000),(30657/40000)), ((143803/200000),(186819/250000)), ((7533/31250),(151933/500000)), ((199601/1000000),(269589/1000000)), ((596369/1000000),(666859/1000000)), ((280189/500000),(648309/1000000)), ((976317/1000000),1), ((192651/500000),(222919/500000)), ((79687/200000),(435447/1000000)), ((98643/100000),1)]
def cutGroup13 : List Cut := [⟨41,1,true,(268553/1000000)⟩, ⟨31,8,false,(666859/1000000)⟩, ⟨32,9,false,(339887/500000)⟩, ⟨42,9,true,(270709/500000)⟩, ⟨43,9,false,(66463/100000)⟩, ⟨44,9,true,(280189/500000)⟩, ⟨45,8,true,(596369/1000000)⟩, ⟨13,9,false,(648309/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨14,0,false,(15301/62500)⟩, ⟨14,6,true,(6767/25000)⟩, ⟨14,7,true,(811/3125)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state126, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state126, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor15.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor15 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hkept120 := retain_endpoints hstate119 retainChecked120
  have hstate120 := replayWithCorners_sound hs hx hr hkept120 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hkept122 := retain_endpoints hstate121 retainChecked122
  have hstate122 := replayWithCorners_sound hs hx hr hkept122 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hstate125 := replayWithCorners_sound hs hx hr hstate124 checked125
  have hkept126 := retain_endpoints hstate125 retainChecked126
  have hstate126 := replayWithCorners_sound hs hx hr hkept126 checked126
  exact coordinate_false p hbox hs hstate126


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmppm
